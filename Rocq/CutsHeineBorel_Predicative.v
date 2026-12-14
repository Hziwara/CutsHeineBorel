(** * Heine-Borel theorems for cuts: predicative formalization

    In this file we work predicatively, following the section
    "Predicative Proofs of the Translated Theorems" of the paper.

    Rocq's [Prop] is impredicative, so we do not use it for the propositions
    of the development.  Instead, we fix a universe [u] (the universe 𝒰 of the
    paper) and every proposition about rational numbers, cuts, etc. is a
    [u]-small type ([Type@{u}]), with the propositions-as-types reading:
    [*] for conjunction, [+] for disjunction, [{x : A & P x}] for existence and
    [Empty_set] for falsity.  The hierarchy [Type@{_}] is predicative, so the
    type checker refuses any definition of a [u]-small proposition that
    quantifies over cuts (whose type lives in [Type@{u+1}]); see the [Fail]
    command before [ChainLowerCut] below.

    The only propositions from [Prop] that we use are the (decidable) order
    relations [Qlt] and [Qle] of the rational numbers. *)

From Coq Require Import
     Vectors.Fin
     QArith.QArith.

Unset Universe Polymorphism.

(** The fixed universe 𝒰 containing [Q] and the index types. *)
Universe u.

(** ** Complemented subsets *)

Record CSet (A : Type) := {
  inner  : A -> Type@{u} ;
  outer  : A -> Type@{u} ;
  disjoint : forall x, inner x -> outer x -> Empty_set
}.

Arguments inner {_} _ _.
Arguments outer {_} _ _.
Arguments disjoint {_} _ _ _ _.

Definition CSet_subset {A} (s t : CSet A) :=
  ((forall x, inner s x -> inner t x) * (forall x, outer t x -> outer s x))%type.

Definition CSet_subset_trans {A} (s t u : CSet A) :
  CSet_subset s t -> CSet_subset t u -> CSet_subset s u.
Proof.
  intros [h1 h2] [h3 h4].
  split; intros x hx; auto.
Defined.

Definition CSet_subset_refl {A} (s : CSet A) : CSet_subset s s.
Proof. split; intros x hx; exact hx. Defined.

Definition CSet_union {A} (s t : CSet A) : CSet A.
Proof.
  refine {|
    inner := fun x => ((outer s x -> inner t x) * (outer t x -> inner s x))%type ;
    outer := fun x => (outer s x * outer t x)%type
  |}.
  intros x [h1 h2] [hs ht].
  exact (disjoint t x (h1 hs) ht).
Defined.

Definition CSet_union_mono {A} {s t u v : CSet A} :
  CSet_subset s t -> CSet_subset u v -> CSet_subset (CSet_union s u) (CSet_union t v).
Proof.
  intros [st1 st2] [uv1 uv2]; split.
  - intros x [h1 h2]; split.
    + intros a. apply uv1, h1, st2, a.
    + intros a. apply st1, h2, uv2, a.
  - intros x [h1 h2]; split; [apply st2|apply uv2]; assumption.
Defined.

Definition CSet_empty {A} : CSet A.
Proof.
  refine {| inner := (fun _ => Empty_set); outer := (fun _ => unit) |}.
  intros x h _; exact h.
Defined.

Definition CSet_empty_subset {A} (s : CSet A) : CSet_subset CSet_empty s.
Proof.
  split.
  - intros x h. destruct h.
  - intros x _. exact tt.
Defined.

Definition CSet_subset_union_empty {A} (s : CSet A) :
  CSet_subset s (CSet_union CSet_empty s).
Proof.
  split.
  - intros x hx. split.
    + intros _. exact hx.
    + intros ho. destruct (disjoint s x hx ho).
  - intros x [_ hx]. exact hx.
Defined.

Definition fin_snoc {n A} (f : Fin.t n -> A) (a : A) : Fin.t (S n) -> A :=
  fun p => Fin.caseS' p (fun _ => A) a f.

Lemma fin_snoc_castSucc {n A} (f : Fin.t n -> A) (a : A) (i : Fin.t n) :
  fin_snoc f a (Fin.FS i) = f i.
Proof. reflexivity. Qed.

Lemma fin_snoc_last {n A} (f : Fin.t n -> A) (a : A) :
  fin_snoc f a (Fin.F1) = a.
Proof. reflexivity. Qed.

Fixpoint CSet_FinUnion {A} {n : nat} (s : Fin.t n -> CSet A) : CSet A :=
  match n as m return (Fin.t m -> CSet A) -> CSet A with
  | O =>
      fun _ => CSet_empty
  | S n' =>
      fun s =>
        CSet_union
          (CSet_FinUnion (fun i => s (Fin.FS i)))
          (s Fin.F1)
  end s.

Definition CSet_FinUnion_outer_elim {A} :
  forall n (s : Fin.t n -> CSet A) x,
    outer (CSet_FinUnion s) x -> forall i, outer (s i) x.
Proof.
  induction n as [|n IH]; intros s x H i.
  - exact (Fin.case0 (fun i => outer (s i) x) i).
  - destruct H as [H1 H2].
    exact (Fin.caseS' i (fun i => outer (s i) x) H2 (fun j => IH _ x H1 j)).
Defined.

Definition CSet_FinUnion_outer_intro {A} :
  forall n (s : Fin.t n -> CSet A) x,
    (forall i, outer (s i) x) -> outer (CSet_FinUnion s) x.
Proof.
  induction n as [|n IH]; intros s x Hall.
  - exact tt.
  - split.
    + apply IH. intros i. exact (Hall (Fin.FS i)).
    + exact (Hall Fin.F1).
Defined.

Definition CSet_antiSubset {A} (s t : CSet A) :=
  {x : A & (inner s x * outer t x)%type}.

Definition CSet_antiSubset_mono_left {A} {s t u : CSet A} :
  CSet_antiSubset s u -> CSet_subset s t -> CSet_antiSubset t u.
Proof.
  intros [x [hx1 hx2]] [h1 _]. exists x; split; [apply h1; exact hx1|exact hx2].
Defined.

Definition CSet_antiSubset_union_mono {A} {s t u : CSet A} :
  CSet_antiSubset (CSet_union s u) (CSet_union t u) -> CSet_antiSubset s t.
Proof.
  intros [x [[h11 h12] [h21 h22]]].
  exists x. split; [| exact h21].
  apply h12. exact h22.
Defined.

Definition CSet_subset_not_antiSubset {A} {s t : CSet A} :
  CSet_subset s t -> CSet_antiSubset s t -> Empty_set.
Proof.
  intros [h1 h2] [x [hx hy]].
  exact (disjoint s x hx (h2 x hy)).
Defined.

(** ** Cuts *)

Module Cuts.
Record t := {
  L : Q -> Type@{u} ;
  U : Q -> Type@{u} ;
  lower : forall x, L x -> forall y, Qle y x -> L y ;
  upper : forall x, U x -> forall y, Qle x y -> U y ;
  open_L : forall x, L x -> {y : Q & (L y * Qlt x y)%type} ;
  open_U : forall x, U x -> {y : Q & (U y * Qlt y x)%type} ;
  L_lt_U : forall x, L x -> forall y, U y -> Qlt x y
}.

Definition le_q (x : t) (q : Q) :=
  forall y, Qlt q y -> U x y.

Definition ge_q (x : t) (q : Q) :=
  forall y, Qlt y q -> L x y.

Definition not_gt_of_le_q (x : t) (q : Q) :
  le_q x q -> L x q -> Empty_set.
Proof.
  intros hle hL.
  destruct (open_L x q hL) as [y [HyL Hylt]].
  pose proof (L_lt_U x y HyL y (hle y Hylt)) as contra.
  destruct (Qlt_irrefl y contra).
Defined.

Definition not_lt_of_ge_q (x : t) (q : Q) :
  ge_q x q -> U x q -> Empty_set.
Proof.
  intros hge hU.
  destruct (open_U x q hU) as [y [HyU Hylt]].
  pose proof (L_lt_U x y (hge y Hylt) y HyU) as contra.
  destruct (Qlt_irrefl y contra).
Defined.

Definition le_q_of_lt {x : t} {q : Q} (h : U x q) : le_q x q.
Proof.
  intros y hy. eapply upper; [exact h|]. apply Qlt_le_weak, hy.
Defined.

Definition ge_q_of_gt {x : t} {q : Q} (h : L x q) : ge_q x q.
Proof.
  intros y hy. eapply lower; [exact h|]. apply Qlt_le_weak, hy.
Defined.

Definition le_q_mono {x : t} {q r : Q} :
  le_q x q -> Qle q r -> le_q x r.
Proof.
  intros hq qr y hyr. apply hq. eapply Qle_lt_trans; [exact qr|exact hyr].
Defined.

Definition ge_q_mono {x : t} {q r : Q} :
  ge_q x q -> Qle r q -> ge_q x r.
Proof.
  intros hq qr y hyr. apply hq. eapply Qlt_le_trans; [exact hyr|exact qr].
Defined.

End Cuts.

Notation Cuts := Cuts.t.

Definition Icc (a b : Q) : CSet Cuts.
Proof.
  refine {|
    inner := fun r => (Cuts.ge_q r a * Cuts.le_q r b)%type ;
    outer := fun r => ((Cuts.ge_q r a -> Cuts.L r b) * (Cuts.le_q r b -> Cuts.U r a))%type
  |}.
  intros r [Hga Hlb] [H1 H2].
  exact (Cuts.not_gt_of_le_q _ _ Hlb (H1 Hga)).
Defined.

Definition Ioo (a b : Q) : CSet Cuts.
Proof.
  refine {|
    inner := fun r => (Cuts.L r a * Cuts.U r b)%type ;
    outer := fun r => ((Cuts.L r a -> Cuts.ge_q r b) * (Cuts.U r b -> Cuts.le_q r a))%type
  |}.
  intros r [HLa HUb] [H1 H2].
  exact (Cuts.not_gt_of_le_q _ _ (H2 HUb) HLa).
Defined.

Definition Icc_mono_right (a b c : Q) (h : Qle b c) :
  CSet_subset (Icc a b) (Icc a c).
Proof.
  split.
  - intros r [Hga Hlb]. split; [assumption|].
    intros y hy. apply Hlb. eapply Qle_lt_trans; [exact h|exact hy].
  - intros r [Hga Hlb]. split.
    + intros H. eapply Cuts.lower; [exact (Hga H)| exact h].
    + intros H. apply Hlb. eapply Cuts.le_q_mono; [apply H|assumption].
Defined.

Definition Icc_mono_left (a b c : Q) (h : Qle c a) :
  CSet_subset (Icc a b) (Icc c b).
Proof.
  split.
  - intros r [Hga Hlb]. split; [|assumption].
    intros y hy. apply Hga. eapply Qlt_le_trans; [exact hy|exact h].
  - intros r [Hga Hlb]. split.
    + intros H. apply Hga. eapply Cuts.ge_q_mono; [apply H|assumption].
    + intros H. eapply Cuts.upper; [exact (Hlb H)| exact h].
Defined.

Definition Icc_sub_Ioo (a b c d : Q) (hac : Qlt c a) (hbd : Qlt b d) :
  CSet_subset (Icc a b) (Ioo c d).
Proof.
  split.
  - intros r [Hga Hlb]. split.
    + apply Hga. exact hac.
    + apply Hlb. exact hbd.
  - intros r [H1 H2]. split.
    + intros H. exact (H1 (H c hac) b hbd).
    + intros H. exact (H2 (H d hbd) a hac).
Defined.

Definition Icc_sub_Icc_union (a b c : Q) :
  CSet_subset (Icc a c) (CSet_union (Icc a b) (Icc b c)).
Proof.
  split.
  - intros r [Hga Hlc]. split.
    + intros [Hgb Hlb]. split; [apply Cuts.ge_q_of_gt, (Hgb Hga)| exact Hlc].
    + intros [Hgb Hlb]. split; [exact Hga| apply Cuts.le_q_of_lt, (Hlb Hlc)].
  - intros r [[H1 H2] [H3 H4]]. split.
    + intros H. apply H3. apply Cuts.ge_q_of_gt. apply H1. exact H.
    + intros H. apply H2. apply Cuts.le_q_of_lt. apply H4. exact H.
Defined.

Definition Icc_empty {a b : Q} (hab : a > b) :
  CSet_subset (Icc a b) (CSet_empty).
Proof.
  split.
  - intros r [Hga Hlb].
    exact (Cuts.not_gt_of_le_q _ _ Hlb (Hga b hab)).
  - intros r _. split; intros H; [ exact (H b hab) | exact (H a hab) ].
Defined.

(** When [b < c], [(a,d) ⊆ (b,d) ⊕ (a,c)] (multiplicative union). *)
Definition Ioo_sub_Ioo_union (a b c d : Q) (hbc : b < c) :
  CSet_subset (Ioo a d) (CSet_union (Ioo b d) (Ioo a c)).
Proof.
  split.
  - intros x [hLa hUd]. split.
    + intros [_ h2]. split; [exact hLa|].
      exact (h2 hUd c hbc).
    + intros [h1 _]. split; [|exact hUd].
      exact (h1 hLa b hbc).
  - intros x [[h1 h2] [h3 h4]]. split.
    + intros hLa. exact (h1 (h3 hLa b hbc)).
    + intros hUd. exact (h4 (h2 hUd c hbc)).
Defined.

Definition Covered (s : CSet Cuts) (n : nat) (qs rs : Fin.t n -> Q) :=
  CSet_subset s (CSet_FinUnion (fun i => Ioo (qs i) (rs i))).

Definition Covered_mono {s t : CSet Cuts} {n} {qs rs} :
  Covered s n qs rs -> CSet_subset t s -> Covered t n qs rs.
Proof. intros H1 H2. eapply CSet_subset_trans; [exact H2|exact H1]. Defined.

Definition UnCovered (s : CSet Cuts) (n : nat) (qs rs : Fin.t n -> Q) :=
  CSet_antiSubset s (CSet_FinUnion (fun i => Ioo (qs i) (rs i))).

Definition UnCovered_mono {s t : CSet Cuts} {n} {qs rs} :
  UnCovered s n qs rs -> CSet_subset s t -> UnCovered t n qs rs.
Proof. intros H1 H2. exact (CSet_antiSubset_mono_left H1 H2). Defined.

Definition UnCovered_snoc {s : CSet Cuts} {n} {qs rs} (qn rn : Q)
      (hs : UnCovered (CSet_union s (Ioo qn rn)) (S n) (fin_snoc qs qn) (fin_snoc rs rn)) :
  UnCovered s n qs rs := CSet_antiSubset_union_mono hs.

Definition Covered_not_UnCovered {s : CSet Cuts} {n} {qs rs} :
  Covered s n qs rs -> UnCovered s n qs rs -> Empty_set.
Proof. intros H. exact (CSet_subset_not_antiSubset H). Defined.

(** ** Rational numbers *)

Definition middleRat (x y : Q) : Q := ((x + y) / 2)%Q.

Lemma Qplus_diag {q : Q}: q+q == 2 * q.
Proof.
  unfold Qeq.
  simpl.
  ring_simplify.
  simpl.
  replace (Z.pow_pos (QDen q) 2) with (Z.pos (Qden q * Qden q)).
  - reflexivity.
  - apply (eq_trans (Pos2Z.inj_mul (Qden q) (Qden q))).
    apply eq_sym.
    apply (eq_trans (Z.pow_pos_fold (QDen q) 2)).
    ring.
Qed.

Lemma middleRat_lt_right_of_lt {x y : Q} :
  x < y -> middleRat x y < y.
Proof.
  intros Hxy. unfold middleRat.
  apply (Qmult_lt_l _ _  2).
  - compute.
    reflexivity.
  - setoid_replace ((2*((x+y)/2))) with (x+y) by now apply Qmult_div_r; discriminate.
    setoid_replace ((2*y)) with (y+y) by now apply (Qeq_sym _ _ Qplus_diag).
    apply Qplus_lt_le_compat; [exact Hxy|apply Qle_refl].
Qed.

Lemma left_lt_middleRat_of_lt {x y : Q} :
  x < y -> x < middleRat x y.
Proof.
  intros Hxy. unfold middleRat.
  apply (Qmult_lt_l _ _  2).
  - compute.
    reflexivity.
  - setoid_replace ((2*x)) with (x+x) by now apply (Qeq_sym _ _ Qplus_diag).
    setoid_replace (2*((x+y)/2)) with (x+y) by now apply Qmult_div_r; discriminate.
    setoid_replace (x+y) with (y+x) by apply Qplus_comm.
    apply Qplus_lt_le_compat; [exact Hxy|apply Qle_refl].
Qed.

(** ** Chains of intervals and the relation [R] *)

(** [fin_weak i] is [i] seen as an element of [Fin.t (S n)]. *)
Fixpoint fin_weak {n} (i : Fin.t n) : Fin.t (S n) :=
  match i in Fin.t m return Fin.t (S m) with
  | Fin.F1 => Fin.F1
  | Fin.FS j => Fin.FS (fin_weak j)
  end.

(** [fin_last n] is the last element [n] of [Fin.t (S n)]. *)
Fixpoint fin_last (n : nat) : Fin.t (S n) :=
  match n with
  | O => Fin.F1
  | S n' => Fin.FS (fin_last n')
  end.

(** [IsChain ι qs rs n F c d] means
    [q_{F(0)} < c], [q_{F(i+1)} < r_{F(i)}] for all [i : [n]], and [d < r_{F(n)}]. *)
Definition IsChain (ι : Type@{u}) (qs rs : ι -> Q) (n : nat) (F : Fin.t (S n) -> ι)
           (c d : Q) : Type@{u} :=
  ((qs (F Fin.F1) < c) *
   ((forall i : Fin.t n, qs (F (Fin.FS i)) < rs (F (fin_weak i))) *
    (d < rs (F (fin_last n)))))%type.

(** The relation [R(c,d)] of the paper (eq. (defR)).  It is [u]-small. *)
Definition ChainR (ι : Type@{u}) (qs rs : ι -> Q) (c d : Q) : Type@{u} :=
  ((d < c) + {n : nat & {F : Fin.t (S n) -> ι & IsChain ι qs rs n F c d}})%type.

Definition IsChain_mono {ι qs rs n F} {c d c' d' : Q} :
  IsChain ι qs rs n F c d -> c <= c' -> d' <= d -> IsChain ι qs rs n F c' d'.
Proof.
  intros [h1 [h2 h3]] hc hd. split; [|split].
  - eapply Qlt_le_trans; [exact h1|exact hc].
  - exact h2.
  - eapply Qle_lt_trans; [exact hd|exact h3].
Defined.

Definition IsChain_single {ι qs rs} (i : ι) (c d : Q) :
  qs i < c -> d < rs i -> IsChain ι qs rs O (fun _ => i) c d.
Proof.
  intros h1 h2. split; [exact h1|split; [|exact h2]].
  intros j. exact (Fin.case0 _ j).
Defined.

Definition IsChain_cons {ι qs rs n} (i : ι) (F : Fin.t (S n) -> ι) (c d : Q) :
  qs i < c -> IsChain ι qs rs n F (rs i) d ->
  IsChain ι qs rs (S n) (fin_snoc F i) c d.
Proof.
  intros h [h1 [h2 h3]].
  split; [exact h|split; [|exact h3]].
  intros j.
  apply (Fin.caseS' j
           (fun j => qs (fin_snoc F i (Fin.FS j)) < rs (fin_snoc F i (fin_weak j)))).
  - exact h1.
  - intros k. exact (h2 k).
Defined.

Definition IsChain_uncons {ι qs rs n} (F : Fin.t (S (S n)) -> ι) (c d : Q) :
  IsChain ι qs rs (S n) F c d ->
  ((qs (F Fin.F1) < c) * IsChain ι qs rs n (fun j => F (Fin.FS j)) (rs (F Fin.F1)) d)%type.
Proof.
  intros [h1 [h2 h3]].
  split; [exact h1|split; [|split]].
  - exact (h2 Fin.F1).
  - intros j. exact (h2 (Fin.FS j)).
  - exact h3.
Defined.

(** Concatenation of two chains. *)
Definition IsChain_concat {ι qs rs} :
  forall n (F : Fin.t (S n) -> ι) c e m (G : Fin.t (S m) -> ι) e' d,
    IsChain ι qs rs n F c e -> IsChain ι qs rs m G e' d ->
    qs (G Fin.F1) < rs (F (fin_last n)) ->
    {k : nat & {H : Fin.t (S k) -> ι & IsChain ι qs rs k H c d}}.
Proof.
  induction n as [|n IH]; intros F c e m G e' d hF hG hb.
  - exists (S m), (fin_snoc G (F Fin.F1)).
    apply IsChain_cons.
    + exact (fst hF).
    + destruct hG as [_ [hG2 hG3]]. split; [exact hb|split; assumption].
  - destruct (IsChain_uncons F c e hF) as [h1 h2].
    destruct (IH _ _ _ m G e' d h2 hG hb) as [k [H hH]].
    exists (S k), (fin_snoc H (F Fin.F1)).
    apply IsChain_cons; assumption.
Defined.

Definition ChainR_lower_right {ι qs rs} {a c c' : Q} :
  ChainR ι qs rs a c -> c' <= c -> ChainR ι qs rs a c'.
Proof.
  intros [h | [n [F hF]]] hc.
  - left. eapply Qle_lt_trans; [exact hc|exact h].
  - right. exists n, F. exact (IsChain_mono hF (Qle_refl _) hc).
Defined.

Definition ChainR_upper_left {ι qs rs} {b c c' : Q} :
  ChainR ι qs rs c b -> c <= c' -> ChainR ι qs rs c' b.
Proof.
  intros [h | [n [F hF]]] hc.
  - left. eapply Qlt_le_trans; [exact h|exact hc].
  - right. exists n, F. exact (IsChain_mono hF hc (Qle_refl _)).
Defined.

Definition ChainR_open_right {ι qs rs} {a c : Q} :
  ChainR ι qs rs a c -> {c' : Q & (ChainR ι qs rs a c' * (c < c'))%type}.
Proof.
  intros [h | [n [F hF]]].
  - exists (middleRat c a). split.
    + left. exact (middleRat_lt_right_of_lt h).
    + exact (left_lt_middleRat_of_lt h).
  - destruct hF as [h1 [h2 h3]].
    exists (middleRat c (rs (F (fin_last n)))). split.
    + right. exists n, F. split; [exact h1|split; [exact h2|]].
      exact (middleRat_lt_right_of_lt h3).
    + exact (left_lt_middleRat_of_lt h3).
Defined.

Definition ChainR_open_left {ι qs rs} {b c : Q} :
  ChainR ι qs rs c b -> {c' : Q & (ChainR ι qs rs c' b * (c' < c))%type}.
Proof.
  intros [h | [n [F hF]]].
  - exists (middleRat b c). split.
    + left. exact (left_lt_middleRat_of_lt h).
    + exact (middleRat_lt_right_of_lt h).
  - destruct hF as [h1 [h2 h3]].
    exists (middleRat (qs (F Fin.F1)) c). split.
    + right. exists n, F. split; [|split; [exact h2|exact h3]].
      exact (left_lt_middleRat_of_lt h1).
    + exact (middleRat_lt_right_of_lt h1).
Defined.

(** Appending [α] at the end of a chain. *)
Definition ChainR_extend_right {ι qs rs} (a : Q) (i : ι) :
  ChainR ι qs rs a (qs i) -> forall d, d < rs i -> ChainR ι qs rs a d.
Proof.
  intros [h | [n [F hF]]] d hd.
  - right. exists O, (fun _ => i). exact (IsChain_single i a d h hd).
  - right.
    exact (IsChain_concat n F a (qs i) O (fun _ => i) (rs (F (fin_last n))) d
             hF (IsChain_single i _ d (snd (snd hF)) hd) (snd (snd hF))).
Defined.

(** Prepending [α] at the beginning of a chain. *)
Definition ChainR_extend_left {ι qs rs} (b : Q) (i : ι) :
  ChainR ι qs rs (rs i) b -> forall c, qs i < c -> ChainR ι qs rs c b.
Proof.
  intros [h | [n [G hG]]] c hc.
  - right. exists O, (fun _ => i). exact (IsChain_single i c b hc h).
  - right.
    exact (IsChain_concat O (fun _ => i) c (qs (G Fin.F1)) n G (rs i) b
             (IsChain_single i c _ hc (fst hG)) hG (fst hG)).
Defined.

(** If [R(a,c)], [R(d,b)] and [d <= c], then [R(a,b)]. *)
Definition ChainR_concat {ι qs rs} {a b c d : Q} :
  ChainR ι qs rs a c -> ChainR ι qs rs d b -> d <= c -> ChainR ι qs rs a b.
Proof.
  intros [hc | [n [F hF]]] [hd | [m [G hG]]] hdc.
  - left. eapply Qlt_trans; [exact hd|]. eapply Qle_lt_trans; [exact hdc|exact hc].
  - right. exists m, G. refine (IsChain_mono hG _ (Qle_refl _)).
    apply Qlt_le_weak. eapply Qle_lt_trans; [exact hdc|exact hc].
  - right. exists n, F. refine (IsChain_mono hF (Qle_refl _) _).
    apply Qlt_le_weak. eapply Qlt_le_trans; [exact hd|exact hdc].
  - right. refine (IsChain_concat n F a c m G d b hF hG _).
    eapply Qlt_trans; [exact (fst hG)|].
    eapply Qle_lt_trans; [exact hdc|exact (snd (snd hF))].
Defined.

(** Lemma (predicative lemma) of the paper:
    if [q_{F(i+1)} < r_{F(i)}] for any [i : [n]], then
    [(q_{F(0)}, r_{F(n)}) ⊆ ⊕_{i : [n+1]} (q_{F(i)}, r_{F(i)})]. *)
Definition chain_Ioo_sub_FinUnion {ι : Type@{u}} {qs rs : ι -> Q} :
  forall n (F : Fin.t (S n) -> ι),
    (forall i : Fin.t n, qs (F (Fin.FS i)) < rs (F (fin_weak i))) ->
    CSet_subset (Ioo (qs (F Fin.F1)) (rs (F (fin_last n))))
                (CSet_FinUnion (fun i => Ioo (qs (F i)) (rs (F i)))).
Proof.
  induction n as [|n IH]; intros F hF.
  - exact (CSet_subset_union_empty _).
  - eapply CSet_subset_trans.
    + exact (Ioo_sub_Ioo_union _ (qs (F (Fin.FS Fin.F1))) (rs (F Fin.F1)) _ (hF Fin.F1)).
    + apply CSet_union_mono; [|apply CSet_subset_refl].
      exact (IH (fun j => F (Fin.FS j)) (fun j => hF (Fin.FS j))).
Defined.

(** If [R(c,d)], then [[c,d]] is covered by a finite multiplicative union. *)
Definition ChainR_Covered {ι : Type@{u}} {qs rs : ι -> Q} {c d : Q} :
  ChainR ι qs rs c d ->
  {n : nat & {is : Fin.t n -> ι &
    Covered (Icc c d) n (fun i => qs (is i)) (fun i => rs (is i))}}.
Proof.
  intros [hdc | [n [F [h1 [h2 h3]]]]].
  - exists O, (Fin.case0 _). unfold Covered.
    eapply CSet_subset_trans; [exact (Icc_empty hdc)|apply CSet_empty_subset].
  - exists (S n), F. unfold Covered.
    eapply CSet_subset_trans; [exact (Icc_sub_Ioo _ _ _ _ h1 h3)|].
    exact (chain_Ioo_sub_FinUnion n F h2).
Defined.

(** ** Lowercuts *)

Module LowerCut.
Record t := {
  L : Q -> Type@{u} ;
  lower : forall x, L x -> forall y, Qle y x -> L y ;
  open_L : forall x, L x -> {y : Q & (L y * Qlt x y)%type}
}.

Definition ge_q (x : t) (q : Q) :=
  forall y, Qlt y q -> L x y.

Definition Icc_outer (q r : Q) (x : t) :=
  ge_q x q -> L x r.

Definition Ioo_outer (q r : Q) (x : t) :=
  L x q -> ge_q x r.

End LowerCut.

Notation LowerCut := LowerCut.t.

(** The impredicative definition (eq:HNLower) of the paper is rejected:
    [Covered] quantifies over cuts, so it is not [u]-small. *)
Fail Definition MaxCoveredEndLowerCut_L (a : Q) (ι : Type@{u}) (qs rs : ι -> Q)
  : Q -> Type@{u} :=
  fun q => {q' : Q & ((q < q') * {n : nat & {is : Fin.t n -> ι &
             Covered (Icc a q') n (fun i => qs (is i)) (fun i => rs (is i))}})%type}.

(** The predicative lowercut [L := { c | R(a,c) }] (eq. (predL) in the paper). *)
Definition ChainLowerCut (a : Q) (ι : Type@{u}) (qs rs : ι -> Q) : LowerCut :=
  {|
    LowerCut.L := ChainR ι qs rs a ;
    LowerCut.lower := fun x hx y hy => ChainR_lower_right hx hy ;
    LowerCut.open_L := fun x hx => ChainR_open_right hx
  |}.

Definition outer_ChainLowerCut (a : Q) (ι : Type@{u}) (qs rs : ι -> Q) :
  forall i, LowerCut.Ioo_outer (qs i) (rs i) (ChainLowerCut a ι qs rs) :=
  fun i hq d hd => ChainR_extend_right a i hq d hd.

Definition ChainLowerCut_ge (a : Q) (ι : Type@{u}) (qs rs : ι -> Q) :
  LowerCut.ge_q (ChainLowerCut a ι qs rs) a :=
  fun y hy => inl hy.

(** Theorem (translated Heine-Borel theorem, Theorem 40 of the paper). *)
Definition HeineBorelL (a b : Q) (ι : Type@{u}) (qs rs : ι -> Q)
  (h : (forall r, (forall i, LowerCut.Ioo_outer (qs i) (rs i) r) -> LowerCut.Icc_outer a b r)) :
  {n : nat & {is : Fin.t n -> ι &
    Covered (Icc a b) n (fun i => qs (is i)) (fun i => rs (is i))}} :=
  ChainR_Covered (h (ChainLowerCut a ι qs rs) (outer_ChainLowerCut a ι qs rs)
                    (ChainLowerCut_ge a ι qs rs)).

Definition LowerCut_toCuts (x : LowerCut) : Cuts := {|
  Cuts.L := LowerCut.L x ;
  Cuts.U := fun _ => Empty_set ;
  Cuts.lower := LowerCut.lower x ;
  Cuts.upper := fun _ h => match h with end ;
  Cuts.open_L := LowerCut.open_L x ;
  Cuts.open_U := fun _ h => match h with end ;
  Cuts.L_lt_U := fun _ _ _ hU => match hU with end
|}.

Definition HeineBorel_LowerCut (a b : Q) (ι : Type@{u}) (qs rs : ι -> Q)
  (h : (forall r, (forall i, LowerCut.Ioo_outer (qs i) (rs i) r) -> LowerCut.Icc_outer a b r)) :
  {n : nat & {is : Fin.t n -> ι &
    (forall r, (forall i, LowerCut.Ioo_outer (qs (is i)) (rs (is i)) r) -> LowerCut.Icc_outer a b r)}}.
Proof.
  destruct (HeineBorelL a b ι qs rs h) as [n [is Hcov]].
  exists n, is.
  intros r Hr hinner.
  assert (Hr' : outer (CSet_FinUnion (fun i => Ioo (qs (is i)) (rs (is i)))) (LowerCut_toCuts r)).
  {
    apply CSet_FinUnion_outer_intro.
    intros i. split.
    - exact (Hr i).
    - intros hU. destruct hU.
  }
  exact (fst (snd Hcov (LowerCut_toCuts r) Hr') hinner).
Defined.

(** ** Uppercuts *)

Module UpperCut.
Record t := {
  U : Q -> Type@{u} ;
  upper : forall x, U x -> forall y, Qle x y -> U y ;
  open_U : forall x, U x -> {y : Q & (U y * Qlt y x)%type}
}.

Definition le_q (x : t) (q : Q) :=
  forall y, Qlt q y -> U x y.

Definition Ioo_outer (q r : Q) (x : t) :=
  U x r -> le_q x q.

Definition Icc_outer (q r : Q) (x : t) :=
  le_q x r -> U x q.

End UpperCut.

Notation UpperCut := UpperCut.t.

Definition UpperCut_toCuts (x : UpperCut) : Cuts := {|
  Cuts.L := fun _ => Empty_set ;
  Cuts.U := UpperCut.U x ;
  Cuts.lower := fun _ h => match h with end ;
  Cuts.upper := UpperCut.upper x ;
  Cuts.open_L := fun _ h => match h with end ;
  Cuts.open_U := UpperCut.open_U x ;
  Cuts.L_lt_U := fun _ hL _ _ => match hL with end
|}.

Definition UpperCut_FinCovering_of_LowerCut_Covering (a b : Q) (ι : Type@{u}) (qs rs : ι -> Q)
  (h : (forall r, (forall i, LowerCut.Ioo_outer (qs i) (rs i) r) -> LowerCut.Icc_outer a b r)) :
  {n : nat & {is : Fin.t n -> ι &
    (forall r, (forall i, UpperCut.Ioo_outer (qs (is i)) (rs (is i)) r) -> UpperCut.Icc_outer a b r)}}.
Proof.
  destruct (HeineBorelL a b ι qs rs h) as [n [is Hcov]].
  exists n, is.
  intros r Hr hinner.
  assert (Hr' : outer (CSet_FinUnion (fun i => Ioo (qs (is i)) (rs (is i)))) (UpperCut_toCuts r)).
  {
    apply CSet_FinUnion_outer_intro.
    intros i. split.
    - intros hL. destruct hL.
    - exact (Hr i).
  }
  exact (snd (snd Hcov (UpperCut_toCuts r) Hr') hinner).
Defined.

Definition UpperCut_Covering_of_LowerCut_Covering (a b : Q) (ι : Type@{u}) (qs rs : ι -> Q)
  (h : (forall r, (forall i, LowerCut.Ioo_outer (qs i) (rs i) r) -> LowerCut.Icc_outer a b r)) :
  (forall r, (forall i, UpperCut.Ioo_outer (qs i) (rs i) r) -> UpperCut.Icc_outer a b r).
Proof.
  intros r Hr.
  destruct (UpperCut_FinCovering_of_LowerCut_Covering a b ι qs rs h) as [n [is His]].
  apply His.
  intros i.
  exact (Hr (is i)).
Defined.

(** The predicative uppercut [U := { c | R(c,b) }]. *)
Definition ChainUpperCut (b : Q) (ι : Type@{u}) (qs rs : ι -> Q) : UpperCut :=
  {|
    UpperCut.U := fun c => ChainR ι qs rs c b ;
    UpperCut.upper := fun x hx y hy => ChainR_upper_left hx hy ;
    UpperCut.open_U := fun x hx => ChainR_open_left hx
  |}.

Definition outer_ChainUpperCut (b : Q) (ι : Type@{u}) (qs rs : ι -> Q) :
  forall i, UpperCut.Ioo_outer (qs i) (rs i) (ChainUpperCut b ι qs rs) :=
  fun i hr c hc => ChainR_extend_left b i hr c hc.

Definition ChainUpperCut_le (b : Q) (ι : Type@{u}) (qs rs : ι -> Q) :
  UpperCut.le_q (ChainUpperCut b ι qs rs) b :=
  fun y hy => inl hy.

Definition HeineBorelU (a b : Q) (ι : Type@{u}) (qs rs : ι -> Q)
  (h : (forall r, (forall i, UpperCut.Ioo_outer (qs i) (rs i) r) -> UpperCut.Icc_outer a b r)) :
  {n : nat & {is : Fin.t n -> ι &
    Covered (Icc a b) n (fun i => qs (is i)) (fun i => rs (is i))}} :=
  ChainR_Covered (h (ChainUpperCut b ι qs rs) (outer_ChainUpperCut b ι qs rs)
                    (ChainUpperCut_le b ι qs rs)).

Definition HeineBorel_UpperCut (a b : Q) (ι : Type@{u}) (qs rs : ι -> Q)
  (h : (forall r, (forall i, UpperCut.Ioo_outer (qs i) (rs i) r) -> UpperCut.Icc_outer a b r)) :
  {n : nat & {is : Fin.t n -> ι &
    (forall r, (forall i, UpperCut.Ioo_outer (qs (is i)) (rs (is i)) r) -> UpperCut.Icc_outer a b r)}}.
Proof.
  destruct (HeineBorelU a b ι qs rs h) as [n [is Hcov]].
  exists n, is.
  intros r Hr hinner.
  assert (Hr' : outer (CSet_FinUnion (fun i => Ioo (qs (is i)) (rs (is i)))) (UpperCut_toCuts r)).
  {
    apply CSet_FinUnion_outer_intro.
    intros i. split.
    - intros hL. destruct hL.
    - exact (Hr i).
  }
  exact (snd (snd Hcov (UpperCut_toCuts r) Hr') hinner).
Defined.

Definition LowerCut_FinCovering_of_UpperCut_Covering (a b : Q) (ι : Type@{u}) (qs rs : ι -> Q)
  (h : (forall r, (forall i, UpperCut.Ioo_outer (qs i) (rs i) r) -> UpperCut.Icc_outer a b r)) :
  {n : nat & {is : Fin.t n -> ι &
    (forall r, (forall i, LowerCut.Ioo_outer (qs (is i)) (rs (is i)) r) -> LowerCut.Icc_outer a b r)}}.
Proof.
  destruct (HeineBorelU a b ι qs rs h) as [n [is Hcov]].
  exists n, is.
  intros r Hr hinner.
  assert (Hr' : outer (CSet_FinUnion (fun i => Ioo (qs (is i)) (rs (is i)))) (LowerCut_toCuts r)).
  {
    apply CSet_FinUnion_outer_intro.
    intros i. split.
    - exact (Hr i).
    - intros hU. destruct hU.
  }
  exact (fst (snd Hcov (LowerCut_toCuts r) Hr') hinner).
Defined.

Definition LowerCut_Covering_of_UpperCut_Covering (a b : Q) (ι : Type@{u}) (qs rs : ι -> Q)
  (h : (forall r, (forall i, UpperCut.Ioo_outer (qs i) (rs i) r) -> UpperCut.Icc_outer a b r)) :
  (forall r, (forall i, LowerCut.Ioo_outer (qs i) (rs i) r) -> LowerCut.Icc_outer a b r).
Proof.
  intros r Hr.
  destruct (LowerCut_FinCovering_of_UpperCut_Covering a b ι qs rs h) as [n [is His]].
  apply His.
  intros i.
  exact (Hr (is i)).
Defined.

(** ** Lower reals and upper reals *)

Module LR.
Record t := {
  L : Q -> Type@{u} ;
  lower : forall x, L x -> forall y, Qle y x -> L y ;
  open_L : forall x, L x -> {y : Q & (L y * Qlt x y)%type} ;
  inhabited : {x : Q & L x}
}.

Definition ge_q (x : t) (q : Q) :=
  forall y, Qlt y q -> L x y.

Definition Icc_outer (q r : Q) (x : t) :=
  ge_q x q -> L x r.

Definition Ioo_outer (q r : Q) (x : t) :=
  L x q -> ge_q x r.

Definition toLowerCut (x : t) : LowerCut :=
  {|
    LowerCut.L := L x ;
    LowerCut.lower := lower x ;
    LowerCut.open_L := open_L x
  |}.

End LR.

Notation LR := LR.t.

Definition LowerCut_toLR (x : LowerCut) (h : {y : Q & LowerCut.L x y}) : LR :=
  {|
    LR.L := LowerCut.L x ;
    LR.lower := LowerCut.lower x ;
    LR.open_L := LowerCut.open_L x ;
    LR.inhabited := h
  |}.

Lemma Qminus_one_lt (a : Q) : a - 1 < a.
Proof.
  apply (Qplus_lt_l _ _ (-a)).
  ring_simplify.
  compute.
  reflexivity.
Qed.

Lemma lt_Qplus_one (b : Q) : b < b + 1.
Proof.
  apply (Qplus_lt_r _ _ (-b)).
  ring_simplify.
  compute.
  reflexivity.
Qed.

Definition LowerCut_Covering_of_LR_Covering (a b : Q) (ι : Type@{u}) (qs rs : ι -> Q)
  (h : (forall r, (forall i, LR.Ioo_outer (qs i) (rs i) r) -> LR.Icc_outer a b r)) :
  (forall r, (forall i, LowerCut.Ioo_outer (qs i) (rs i) r) -> LowerCut.Icc_outer a b r) :=
  fun r Hr ha => h (LowerCut_toLR r (existT _ (a - 1) (ha _ (Qminus_one_lt a)))) Hr ha.

Definition HeineBorel_LR (a b : Q) (ι : Type@{u}) (qs rs : ι -> Q)
  (h : (forall r, (forall i, LR.Ioo_outer (qs i) (rs i) r) -> LR.Icc_outer a b r)) :
  {n : nat & {is : Fin.t n -> ι &
    (forall r, (forall i, LR.Ioo_outer (qs (is i)) (rs (is i)) r) -> LR.Icc_outer a b r)}}.
Proof.
  destruct (HeineBorel_LowerCut a b ι qs rs (LowerCut_Covering_of_LR_Covering a b ι qs rs h))
    as [n [is Hcov]].
  exists n, is.
  intros r hIoo.
  exact (Hcov (LR.toLowerCut r) hIoo).
Defined.

Module UR.
Record t := {
  U : Q -> Type@{u} ;
  upper : forall x, U x -> forall y, Qle x y -> U y ;
  open_U : forall x, U x -> {y : Q & (U y * Qlt y x)%type} ;
  inhabited : {x : Q & U x}
}.

Definition le_q (x : t) (q : Q) :=
  forall y, Qlt q y -> U x y.

Definition Icc_outer (q r : Q) (x : t) :=
  le_q x r -> U x q.

Definition Ioo_outer (q r : Q) (x : t) :=
  U x r -> le_q x q.

Definition toUpperCut (x : t) : UpperCut :=
  {|
    UpperCut.U := U x ;
    UpperCut.upper := upper x ;
    UpperCut.open_U := open_U x
  |}.

End UR.

Notation UR := UR.t.

Definition UpperCut_toUR (x : UpperCut) (h : {y : Q & UpperCut.U x y}) : UR :=
  {|
    UR.U := UpperCut.U x ;
    UR.upper := UpperCut.upper x ;
    UR.open_U := UpperCut.open_U x ;
    UR.inhabited := h
  |}.

Definition UpperCut_Covering_of_UR_Covering (a b : Q) (ι : Type@{u}) (qs rs : ι -> Q)
  (h : (forall r, (forall i, UR.Ioo_outer (qs i) (rs i) r) -> UR.Icc_outer a b r)) :
  (forall r, (forall i, UpperCut.Ioo_outer (qs i) (rs i) r) -> UpperCut.Icc_outer a b r) :=
  fun r Hr hb => h (UpperCut_toUR r (existT _ (b + 1) (hb _ (lt_Qplus_one b)))) Hr hb.

Definition HeineBorel_UR (a b : Q) (ι : Type@{u}) (qs rs : ι -> Q)
  (h : (forall r, (forall i, UR.Ioo_outer (qs i) (rs i) r) -> UR.Icc_outer a b r)) :
  {n : nat & {is : Fin.t n -> ι &
    (forall r, (forall i, UR.Ioo_outer (qs (is i)) (rs (is i)) r) -> UR.Icc_outer a b r)}}.
Proof.
  destruct (HeineBorel_UpperCut a b ι qs rs (UpperCut_Covering_of_UR_Covering a b ι qs rs h))
    as [n [is Hcov]].
  exists n, is.
  intros r hIoo.
  exact (Hcov (UR.toUpperCut r) hIoo).
Defined.

(** ** Contraposed Heine-Borel theorem for cuts (Theorem 41 of the paper) *)

(** When [R(a,b)] fails, [x := (L, U)] with [L := { c | R(a,c) }] and
    [U := { c | R(c,b) }] is a cut. *)
Definition ChainCut (a b : Q) (ι : Type@{u}) (qs rs : ι -> Q)
           (h : ChainR ι qs rs a b -> Empty_set) : Cuts :=
  {|
    Cuts.L := ChainR ι qs rs a ;
    Cuts.U := fun c => ChainR ι qs rs c b ;
    Cuts.lower := fun x hx y hy => ChainR_lower_right hx hy ;
    Cuts.upper := fun x hx y hy => ChainR_upper_left hx hy ;
    Cuts.open_L := fun x hx => ChainR_open_right hx ;
    Cuts.open_U := fun x hx => ChainR_open_left hx ;
    Cuts.L_lt_U := fun x hx y hy =>
      match Qlt_le_dec x y with
      | left hlt => hlt
      | right hle => match h (ChainR_concat hx hy hle) with end
      end
  |}.

(** Theorem 41: if no finite multiplicative union of the [(q_α, r_α)] covers
    [[a,b]], then [[a,b]^+] and [⋂_α (q_α, r_α)^-] overlap.  The element of
    the intersection is given explicitly by [ChainCut]. *)
Definition HeineBorel_Contraposed (a b : Q) (ι : Type@{u}) (qs rs : ι -> Q)
  (h : forall (n : nat) (is : Fin.t n -> ι),
      Covered (Icc a b) n (fun i => qs (is i)) (fun i => rs (is i)) -> Empty_set) :
  {x : Cuts & (inner (Icc a b) x * (forall i, outer (Ioo (qs i) (rs i)) x))%type}.
Proof.
  set (hR := fun r : ChainR ι qs rs a b =>
               let (n, p) := ChainR_Covered r in let (is, hcov) := p in h n is hcov).
  exists (ChainCut a b ι qs rs hR).
  split.
  - split.
    + intros y hy. left. exact hy.
    + intros y hy. left. exact hy.
  - intros i. split.
    + intros hq d hd. exact (ChainR_extend_right a i hq d hd).
    + intros hr c hc. exact (ChainR_extend_left b i hr c hc).
Defined.
