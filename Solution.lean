/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Filter SimpleGraph
open scoped Topology Asymptotics

namespace Erdos627

section Helpers

open scoped Classical

/-! ### Part 1: Elementary Finite Bernoulli Product Space -/

private def bWeight {E : Type*} [Fintype E] (p : ℝ) (g : E → Bool) : ℝ :=
  ∏ e : E, if g e then p else 1 - p

private lemma bWeight_pos {E : Type*} [Fintype E] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : E → Bool) : 0 < bWeight p g := by
  unfold bWeight
  apply Finset.prod_pos
  intro e _
  cases g e <;> simp <;> linarith

private lemma sum_bWeight_eq_one {E : Type*} [Fintype E] (p : ℝ) :
    ∑ g : E → Bool, bWeight p g = 1 := by
  unfold bWeight
  have h := (Fintype.prod_sum (fun (_ : E) (b : Bool) => if b then p else 1 - p)).symm
  rw [h]
  apply Finset.prod_eq_one
  intro e _
  simp

private noncomputable def bProb {E : Type*} [Fintype E] (p : ℝ) (P : (E → Bool) → Prop) : ℝ :=
  ∑ g : E → Bool, if P g then bWeight p g else 0

private lemma bProb_nonneg {E : Type*} [Fintype E] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (P : (E → Bool) → Prop) : 0 ≤ bProb p P := by
  unfold bProb
  apply Finset.sum_nonneg
  intro g _
  split_ifs
  · exact (bWeight_pos hp0 hp1 g).le
  · exact le_rfl

private lemma bProb_mono {E : Type*} [Fintype E] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {P Q : (E → Bool) → Prop} (h : ∀ g, P g → Q g) : bProb p P ≤ bProb p Q := by
  unfold bProb
  apply Finset.sum_le_sum
  intro g _
  by_cases hp : P g
  · simp [hp, h g hp]
  · simp only [hp, ↓reduceIte]
    split_ifs
    · exact (bWeight_pos hp0 hp1 g).le
    · exact le_rfl

private lemma bProb_true {E : Type*} [Fintype E] (p : ℝ) :
    bProb p (fun _ : E → Bool => True) = 1 := by
  simp [bProb, sum_bWeight_eq_one]

private lemma bProb_and_not_add {E : Type*} [Fintype E] (p : ℝ)
    (P Q : (E → Bool) → Prop) :
    bProb p (fun g => P g ∧ ¬ Q g) + bProb p (fun g => P g ∧ Q g) = bProb p P := by
  unfold bProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hp : P g <;> by_cases hq : Q g <;> simp [hp, hq]

private lemma exists_of_bProb_pos {E : Type*} [Fintype E] {p : ℝ}
    {P : (E → Bool) → Prop} (hpos : 0 < bProb p P) : ∃ g : E → Bool, P g := by
  by_contra h
  push Not at h
  have hzero : bProb p P = 0 := by
    unfold bProb
    apply Finset.sum_eq_zero
    intro g _
    simp [h g]
  linarith

private noncomputable def splitEquiv {E : Type*} (S : Finset E) :
    (E → Bool) ≃ ({e : E // e ∈ S} → Bool) × ({e : E // e ∉ S} → Bool) where
  toFun g := (fun e => g e.1, fun e => g e.1)
  invFun fg e := if h : e ∈ S then fg.1 ⟨e, h⟩ else fg.2 ⟨e, h⟩
  left_inv g := by
    funext e
    by_cases h : e ∈ S <;> simp [h]
  right_inv fg := by
    rcases fg with ⟨f, g⟩
    ext ⟨e, he⟩ <;> simp [he]

private lemma bWeight_split {E : Type*} [Fintype E] (p : ℝ) (S : Finset E) (g : E → Bool) :
    bWeight p g = bWeight p (splitEquiv S g).1 * bWeight p (splitEquiv S g).2 := by
  unfold bWeight
  convert (Fintype.prod_subtype_mul_prod_subtype (fun e : E => e ∈ S)
    (fun e => if g e then p else 1 - p)).symm <;> rfl

private lemma bProb_indep_of_disjoint_support {E : Type*} [Fintype E] (p : ℝ) (S : Finset E)
    {P Q : (E → Bool) → Prop}
    (hP : ∀ g₁ g₂, (∀ e ∈ S, g₁ e = g₂ e) → (P g₁ ↔ P g₂))
    (hQ : ∀ g₁ g₂, (∀ e ∉ S, g₁ e = g₂ e) → (Q g₁ ↔ Q g₂)) :
    bProb p (fun g => P g ∧ Q g) = bProb p P * bProb p Q := by
  let P₁ : ({e : E // e ∈ S} → Bool) → Prop :=
    fun f => P ((splitEquiv S).symm (f, fun _ => false))
  let Q₂ : ({e : E // e ∉ S} → Bool) → Prop :=
    fun h => Q ((splitEquiv S).symm (fun _ => false, h))
  have hP_iff : ∀ g, P g ↔ P₁ (splitEquiv S g).1 := fun g =>
    hP g _ (fun e he => by simp [splitEquiv, he])
  have hQ_iff : ∀ g, Q g ↔ Q₂ (splitEquiv S g).2 := fun g =>
    hQ g _ (fun e he => by simp [splitEquiv, he])
  have hPQ_sum : bProb p (fun g => P g ∧ Q g) =
      bProb p P₁ * bProb p Q₂ := by
    unfold bProb
    rw [Fintype.sum_equiv (splitEquiv S) _ (fun fg =>
      (if P₁ fg.1 then bWeight p fg.1 else 0) * (if Q₂ fg.2 then bWeight p fg.2 else 0))]
    · simp only [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      convert rfl
    · intro g
      simp only [hP_iff g, hQ_iff g, bWeight_split p S g]
      by_cases h1 : P₁ (splitEquiv S g).1 <;> by_cases h2 : Q₂ (splitEquiv S g).2 <;> simp [h1, h2]
  have hP_eq : bProb p P = bProb p P₁ := by
    unfold bProb
    rw [Fintype.sum_equiv (splitEquiv S) _ (fun fg =>
      (if P₁ fg.1 then bWeight p fg.1 else 0) * bWeight p fg.2)]
    · simp only [Fintype.sum_prod_type]
      have hinner : ∀ f : {e : E // e ∈ S} → Bool,
          ∑ h : {e : E // e ∉ S} → Bool, (if P₁ f then bWeight p f else 0) * bWeight p h =
            if P₁ f then bWeight p f else 0 := fun f => by
        rw [← Finset.mul_sum]
        have hs1 : (∑ i : {e : E // e ∉ S} → Bool, bWeight p i) = 1 := by convert sum_bWeight_eq_one p
        rw [hs1, mul_one]
      simp_rw [hinner]
      convert rfl
    · intro g
      simp only [hP_iff g, bWeight_split p S g]
      by_cases h1 : P₁ (splitEquiv S g).1 <;> simp [h1]
  have hQ_eq : bProb p Q = bProb p Q₂ := by
    unfold bProb
    rw [Fintype.sum_equiv (splitEquiv S) _ (fun fg =>
      bWeight p fg.1 * (if Q₂ fg.2 then bWeight p fg.2 else 0))]
    · simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hinner : ∀ h : {e : E // e ∉ S} → Bool,
          ∑ f : {e : E // e ∈ S} → Bool, bWeight p f * (if Q₂ h then bWeight p h else 0) =
            if Q₂ h then bWeight p h else 0 := fun h => by
        rw [← Finset.sum_mul]
        have hs1 : (∑ i : {e : E // e ∈ S} → Bool, bWeight p i) = 1 := by convert sum_bWeight_eq_one p
        rw [hs1, one_mul]
      simp_rw [hinner]
      convert rfl
    · intro g
      simp only [hQ_iff g, bWeight_split p S g]
      by_cases h2 : Q₂ (splitEquiv S g).2 <;> simp [h2]
  rw [hPQ_sum, hP_eq, hQ_eq]

private lemma bProb_const_on {E : Type*} [Fintype E] (p : ℝ) (S : Finset E) (b : Bool) :
    bProb p (fun g => ∀ e ∈ S, g e = b) = (if b then p else 1 - p) ^ S.card := by
  let P₁ : ({e : E // e ∈ S} → Bool) → Prop := fun f => f = fun _ => b
  have hP_iff : ∀ g, (∀ e ∈ S, g e = b) ↔ P₁ (splitEquiv S g).1 := by
    intro g
    constructor
    · intro h; funext ⟨e, he⟩; exact h e he
    · intro h e he; exact congrFun h ⟨e, he⟩
  unfold bProb
  rw [Fintype.sum_equiv (splitEquiv S) _ (fun fg =>
    (if P₁ fg.1 then bWeight p fg.1 else 0) * bWeight p fg.2)]
  · simp only [Fintype.sum_prod_type]
    have hinner : ∀ f : {e : E // e ∈ S} → Bool,
        ∑ h : {e : E // e ∉ S} → Bool, (if P₁ f then bWeight p f else 0) * bWeight p h =
          if P₁ f then bWeight p f else 0 := fun f => by
      rw [← Finset.mul_sum]
      have hs1 : (∑ i : {e : E // e ∉ S} → Bool, bWeight p i) = 1 := by convert sum_bWeight_eq_one p
      rw [hs1, mul_one]
    simp_rw [hinner]
    have hsingle : ∑ f : {e : E // e ∈ S} → Bool, (if f = fun _ => b then bWeight p f else 0) =
        bWeight p (fun _ : {e : E // e ∈ S} => b) := by
      simp
    rw [hsingle]
    unfold bWeight
    simp
  · intro g
    simp only [hP_iff g, bWeight_split p S g]
    by_cases h1 : P₁ (splitEquiv S g).1 <;> simp [h1]

/-! ### Part 2: Finite Asymmetric Lovász Local Lemma -/

private lemma lovasz_local_lemma {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (A : I → (E → Bool) → Prop)
    (supp : I → Finset E)
    (hdep : ∀ i g₁ g₂, (∀ e ∈ supp i, g₁ e = g₂ e) → (A i g₁ ↔ A i g₂))
    (Γ : I → Finset I)
    (hΓ : ∀ i j, j ≠ i → ¬ Disjoint (supp i) (supp j) → j ∈ Γ i)
    (x : I → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hlll : ∀ i, bProb p (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    ∃ g : E → Bool, ∀ i : I, ¬ A i g := by
  let avoid : Finset I → (E → Bool) → Prop := fun J g => ∀ j ∈ J, ¬ A j g
  have hmain : ∀ m : ℕ, ∀ J : Finset I, J.card = m →
      0 < bProb p (avoid J) ∧
      ∀ i ∉ J, bProb p (fun g => A i g ∧ avoid J g) ≤ x i * bProb p (avoid J) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro J hJcard
      have hpos : 0 < bProb p (avoid J) := by
        rcases J.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
        · have heq : avoid ∅ = fun _ => True := by funext g; simp [avoid]
          rw [heq, bProb_true]; norm_num
        · let J' := J.erase a
          have hJ'card : J'.card < m := by
            rw [← hJcard]; exact Finset.card_erase_lt_of_mem ha
          obtain ⟨hJ'pos, hJ'ub⟩ := ih J'.card hJ'card J' rfl
          have ha_not : a ∉ J' := Finset.notMem_erase a J
          have h1 := hJ'ub a ha_not
          have hsplit : bProb p (avoid J) + bProb p (fun g => avoid J' g ∧ A a g) =
              bProb p (avoid J') := by
            have heq1 : avoid J = fun g => avoid J' g ∧ ¬ A a g := by
              funext g; apply propext
              simp only [avoid, J', Finset.mem_erase]
              constructor
              · intro h; exact ⟨fun j hj => h j hj.2, h a ha⟩
              · rintro ⟨h1', h2'⟩ j hj
                by_cases hja : j = a
                · subst hja; exact h2'
                · exact h1' j ⟨hja, hj⟩
            rw [heq1]
            exact bProb_and_not_add p (avoid J') (A a)
          have hcomm : bProb p (fun g => avoid J' g ∧ A a g) =
              bProb p (fun g => A a g ∧ avoid J' g) := by
            congr 1; funext g; exact propext and_comm
          have hsub : (1 - x a) * bProb p (avoid J') ≤ bProb p (avoid J) := by
            linarith
          have h1xa : 0 < 1 - x a := by linarith [hx1 a]
          exact lt_of_lt_of_le (mul_pos h1xa hJ'pos) hsub
      refine ⟨hpos, fun i hi => ?_⟩
      let J1 := J ∩ Γ i
      let J2 := J \ Γ i
      -- Step 1: A i is independent of avoid J2
      have hindep : bProb p (fun g => A i g ∧ avoid J2 g) =
          bProb p (A i) * bProb p (avoid J2) := by
        apply bProb_indep_of_disjoint_support p (supp i) (hdep i)
        intro g₁ g₂ hagree
        simp only [avoid]
        apply forall_congr'
        intro j
        apply imp_congr_right
        intro hj
        have hj_notΓ : j ∉ Γ i := (Finset.mem_sdiff.mp hj).2
        have hji : j ≠ i := fun h => hi (h ▸ (Finset.mem_sdiff.mp hj).1)
        have hdisj : Disjoint (supp i) (supp j) := by
          by_contra hnd
          exact hj_notΓ (hΓ i j hji hnd)
        exact not_congr (hdep j g₁ g₂ (fun e he => hagree e (Finset.disjoint_right.mp hdisj he)))
      have hmono : bProb p (fun g => A i g ∧ avoid J g) ≤
          bProb p (fun g => A i g ∧ avoid J2 g) := by
        apply bProb_mono hp0 hp1
        intro g ⟨hAi, hAv⟩
        exact ⟨hAi, fun j hj => hAv j (Finset.sdiff_subset hj)⟩
      -- Step 2: By induction on K ⊆ J1, bProb (avoid (J2 ∪ K)) ≥ (∏ j ∈ K, (1 - x j)) * bProb (avoid J2)
      have hK_lb : ∀ K : Finset I, K ⊆ J1 →
          (∏ j ∈ K, (1 - x j)) * bProb p (avoid J2) ≤ bProb p (avoid (J2 ∪ K)) := by
        intro K
        induction K using Finset.induction_on with
        | empty =>
          intro _; simp
        | @insert a K haK ihK =>
          intro hsub
          have haJ1 : a ∈ J1 := hsub (Finset.mem_insert_self a K)
          have hKsub : K ⊆ J1 := (Finset.subset_insert a K).trans hsub
          have hIHK := ihK hKsub
          have ha_not_J2 : a ∉ J2 := by
            intro h
            exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp haJ1).2
          have ha_not_u : a ∉ J2 ∪ K := by
            simp [ha_not_J2, haK]
          have hsubJ : J2 ∪ K ⊂ J := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · exact Finset.union_subset Finset.sdiff_subset (hKsub.trans Finset.inter_subset_left)
            · intro heq
              have haJ : a ∈ J := (Finset.mem_inter.mp haJ1).1
              rw [← heq] at haJ
              exact ha_not_u haJ
          have hlt : (J2 ∪ K).card < m := hJcard ▸ Finset.card_lt_card hsubJ
          obtain ⟨_, hJ2K_ub⟩ := ih (J2 ∪ K).card hlt (J2 ∪ K) rfl
          have hstep := hJ2K_ub a ha_not_u
          have hsplit : bProb p (avoid (J2 ∪ insert a K)) +
              bProb p (fun g => avoid (J2 ∪ K) g ∧ A a g) = bProb p (avoid (J2 ∪ K)) := by
            have heq : avoid (J2 ∪ insert a K) = fun g => avoid (J2 ∪ K) g ∧ ¬ A a g := by
              funext g; apply propext
              simp only [avoid, Finset.mem_union, Finset.mem_insert]
              constructor
              · intro h
                exact ⟨fun j hj => h j (by rcases hj with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)),
                  h a (Or.inr (Or.inl rfl))⟩
              · rintro ⟨h1, h2⟩ j (hj | rfl | hj)
                · exact h1 j (Or.inl hj)
                · exact h2
                · exact h1 j (Or.inr hj)
            rw [heq]
            exact bProb_and_not_add p (avoid (J2 ∪ K)) (A a)
          have hcomm : bProb p (fun g => avoid (J2 ∪ K) g ∧ A a g) =
              bProb p (fun g => A a g ∧ avoid (J2 ∪ K) g) := by
            congr 1; funext g; exact propext and_comm
          have h1xa_nn : 0 ≤ 1 - x a := by linarith [hx1 a]
          rw [Finset.prod_insert haK, mul_assoc]
          calc (1 - x a) * ((∏ j ∈ K, (1 - x j)) * bProb p (avoid J2))
              ≤ (1 - x a) * bProb p (avoid (J2 ∪ K)) := mul_le_mul_of_nonneg_left hIHK h1xa_nn
            _ ≤ bProb p (avoid (J2 ∪ insert a K)) := by linarith
      have hJ_union : J2 ∪ J1 = J := by
        ext j; simp only [J1, J2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hJ1_lb : (∏ j ∈ J1, (1 - x j)) * bProb p (avoid J2) ≤ bProb p (avoid J) := by
        rw [← hJ_union]
        exact hK_lb J1 Finset.Subset.rfl
      have hprod_le : ∏ j ∈ Γ i, (1 - x j) ≤ ∏ j ∈ J1, (1 - x j) := by
        have hsub : J1 ⊆ Γ i := Finset.inter_subset_right
        rw [← Finset.prod_sdiff hsub]
        have h1 : ∏ j ∈ Γ i \ J1, (1 - x j) ≤ 1 := by
          have haux : ∀ s : Finset I, ∏ j ∈ s, (1 - x j) ≤ 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s has ihs =>
              rw [Finset.prod_insert has]
              have ha0 : 0 ≤ 1 - x a := by linarith [hx1 a]
              have ha1 : 1 - x a ≤ 1 := by linarith [hx0 a]
              have hs0 : 0 ≤ ∏ j ∈ s, (1 - x j) := Finset.prod_nonneg (fun j _ => by linarith [hx1 j])
              nlinarith
          exact haux _
        have h2 : 0 ≤ ∏ j ∈ J1, (1 - x j) :=
          Finset.prod_nonneg (fun j _ => by linarith [hx1 j])
        nlinarith
      have hJ2_nn : 0 ≤ bProb p (avoid J2) := bProb_nonneg hp0 hp1 _
      calc bProb p (fun g => A i g ∧ avoid J g)
          ≤ bProb p (fun g => A i g ∧ avoid J2 g) := hmono
        _ = bProb p (A i) * bProb p (avoid J2) := hindep
        _ ≤ (x i * ∏ j ∈ Γ i, (1 - x j)) * bProb p (avoid J2) :=
              mul_le_mul_of_nonneg_right (hlll i) hJ2_nn
        _ ≤ (x i * ∏ j ∈ J1, (1 - x j)) * bProb p (avoid J2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (hx0 i)) hJ2_nn
        _ = x i * ((∏ j ∈ J1, (1 - x j)) * bProb p (avoid J2)) := by ring
        _ ≤ x i * bProb p (avoid J) := mul_le_mul_of_nonneg_left hJ1_lb (hx0 i)
  obtain ⟨hpos, _⟩ := hmain (Finset.univ : Finset I).card Finset.univ rfl
  obtain ⟨g, hg⟩ := exists_of_bProb_pos hpos
  exact ⟨g, fun i => hg i (Finset.mem_univ i)⟩

/-! ### Part 3: Graph Edges, Cliques, Independent Sets, and Colorings -/

private abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

private noncomputable def edgesIn {n : ℕ} (S : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter (fun e : Edge n => ∀ u ∈ e.1, u ∈ S)

private lemma mem_edgesIn {n : ℕ} {S : Finset (Fin n)} {e : Edge n} :
    e ∈ edgesIn S ↔ ∀ u ∈ e.1, u ∈ S := by
  simp [edgesIn]

private lemma card_edgesIn {n : ℕ} (S : Finset (Fin n)) :
    (edgesIn S).card = S.card.choose 2 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.choose_zero_succ, Finset.card_eq_zero]
    ext e
    simp only [mem_edgesIn, Finset.notMem_empty, iff_false, not_forall]
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, Sym2.mem_mk_left u v, fun h => h⟩
  | @insert a S haS ih =>
    rw [Finset.card_insert_of_notMem haS, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    let newE : Finset (Edge n) := S.attach.image (fun b =>
      ⟨s(a, b.1), by
        rw [Sym2.mk_isDiag_iff]
        intro h; exact haS (h ▸ b.2)⟩)
    have hdisj : Disjoint (edgesIn S) newE := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he2
      exact haS (mem_edgesIn.mp he1 a (Sym2.mem_mk_left a b.1))
    have hunion : edgesIn (insert a S) = edgesIn S ∪ newE := by
      ext ⟨e, he⟩
      simp only [Finset.mem_union, mem_edgesIn, newE, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Subtype.mk.injEq]
      induction e using Sym2.ind with
      | _ u v =>
        rw [Sym2.mk_isDiag_iff] at he
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | huS, rfl | hvS⟩
          · exact (he rfl).elim
          · right; exact ⟨v, hvS, rfl⟩
          · right; exact ⟨u, huS, Sym2.eq_swap⟩
          · left; exact ⟨huS, hvS⟩
        · rintro (⟨huS, hvS⟩ | ⟨b, hbS, hEq⟩)
          · exact ⟨Or.inr huS, Or.inr hvS⟩
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inl rfl, Or.inr hbS⟩
            · exact ⟨Or.inr hbS, Or.inl rfl⟩
    have hnew_card : newE.card = S.card := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro ⟨b1, hb1⟩ ⟨b2, hb2⟩ h
        simp only [Subtype.mk.injEq, Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨h1, h2⟩
        · rfl
        · exact (haS (h1.symm ▸ hb2)).elim
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hnew_card]

private def toGraph {n : ℕ} (g : Edge n → Bool) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : ¬ s(u, v).IsDiag, g ⟨s(u, v), h⟩ = true
  symm := ⟨fun u v ⟨h, hg⟩ => by
    have h' : ¬ s(v, u).IsDiag := by rwa [Sym2.eq_swap]
    refine ⟨h', ?_⟩
    convert hg using 2
    exact Subtype.ext Sym2.eq_swap⟩
  loopless := ⟨fun v ⟨h, _⟩ => h (Sym2.mk_isDiag_iff.mpr rfl)⟩

private lemma count_triangles_intersecting {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter (fun T : {T : Finset (Fin n) // T.card = 3} =>
      ¬ Disjoint (edgesIn S) (edgesIn T.1))).card ≤ S.card.choose 2 * n := by
  let F := Finset.univ.filter (fun T : {T : Finset (Fin n) // T.card = 3} =>
    ¬ Disjoint (edgesIn S) (edgesIn T.1))
  let mapFn : Edge n × Fin n → Finset (Fin n) := fun p =>
    insert p.2 (p.1.1.toFinset)
  have hsub : F.image Subtype.val ⊆ (edgesIn S ×ˢ (Finset.univ : Finset (Fin n))).image mapFn := by
    intro T hT
    obtain ⟨⟨T, hT3⟩, hTmem, rfl⟩ := Finset.mem_image.mp hT
    have hnd : ¬ Disjoint (edgesIn S) (edgesIn T) := (Finset.mem_filter.mp hTmem).2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨e, heS, heT⟩ := hnd
    have he_sub : e.1.toFinset ⊆ T := by
      intro u hu
      exact mem_edgesIn.mp heT u (Sym2.mem_toFinset.mp hu)
    have he_card : e.1.toFinset.card = 2 := by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
        simp [Sym2.toFinset_mk_eq, Finset.card_pair huv]
    have hdiff_ne : (T \ e.1.toFinset).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub' : T ⊆ e.1.toFinset := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub'
      omega
    obtain ⟨w, hw⟩ := hdiff_ne
    have hwT : w ∈ T := (Finset.mem_sdiff.mp hw).1
    have hwnot : w ∉ e.1.toFinset := (Finset.mem_sdiff.mp hw).2
    have hTeq : insert w e.1.toFinset = T := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset hwT he_sub
      · rw [Finset.card_insert_of_notMem hwnot, he_card, hT3]
    exact Finset.mem_image.mpr ⟨(e, w), Finset.mem_product.mpr ⟨heS, Finset.mem_univ w⟩, hTeq⟩
  calc F.card
      = (F.image Subtype.val).card := (Finset.card_image_of_injective F Subtype.val_injective).symm
    _ ≤ ((edgesIn S ×ˢ (Finset.univ : Finset (Fin n))).image mapFn).card := Finset.card_le_card hsub
    _ ≤ (edgesIn S ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_image_le
    _ = (edgesIn S).card * n := by simp [Finset.card_product]
    _ = S.card.choose 2 * n := by rw [card_edgesIn]

private lemma chromaticNumber_mul_indep_ge {n k : ℕ} (G : SimpleGraph (Fin n))
    (hno : ∀ S : Finset (Fin n), S.card = k → ¬ G.IsIndepSet (S : Set (Fin n))) :
    n ≤ G.chromaticNumber.toNat * k := by
  have hcol_n : G.Colorable n :=
    ⟨SimpleGraph.Coloring.mk id (fun {u v} hadj => G.ne_of_adj hadj)⟩
  have hne_top : G.chromaticNumber ≠ ⊤ := by
    intro htop
    have hle : G.chromaticNumber ≤ (n : ℕ∞) := hcol_n.chromaticNumber_le
    rw [htop] at hle
    exact (ENat.natCast_lt_top n).not_ge hle
  have hcol : G.Colorable G.chromaticNumber.toNat :=
    SimpleGraph.colorable_of_chromaticNumber_ne_top hne_top
  obtain ⟨C⟩ := hcol
  let m := G.chromaticNumber.toNat
  have hcover : (Finset.univ : Finset (Fin n)) =
      (Finset.univ : Finset (Fin m)).biUnion (fun c => Finset.univ.filter (fun v => C v = c)) := by
    ext v; simp
  have hclass_le : ∀ c : Fin m, (Finset.univ.filter (fun v => C v = c)).card ≤ k := by
    intro c
    by_contra hgt
    push Not at hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hgt)
    apply hno S hScard
    intro u hu v hv huv hadj
    have hCu : C u = c := (Finset.mem_filter.mp (hSsub hu)).2
    have hCv : C v = c := (Finset.mem_filter.mp (hSsub hv)).2
    exact C.valid hadj (hCu.trans hCv.symm)
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ = ((Finset.univ : Finset (Fin m)).biUnion
          (fun c => Finset.univ.filter (fun v => C v = c))).card := by conv_lhs => rw [hcover]
    _ ≤ ∑ c : Fin m, (Finset.univ.filter (fun v => C v = c)).card := Finset.card_biUnion_le
    _ ≤ ∑ _c : Fin m, k := Finset.sum_le_sum (fun c _ => hclass_le c)
    _ = m * k := by simp

/-! ### Part 4: Elementary Real Inequalities for Spencer's LLL Parameters -/

private lemma one_sub_pow_ge {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1x : 0 ≤ 1 - x := by linarith
    have h1 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have h2 : (m : ℝ) * x ^ 2 ≥ 0 := by positivity
    nlinarith

private lemma one_sub_ge_exp_neg_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : Real.exp (2 * x) * (1 - x) ≥ 1 := by
    have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    have h3 : 1 - x ≥ 0 := by linarith
    have h4 : (1 + 2 * x) * (1 - x) = 1 + x * (1 - 2 * x) := by ring
    have h5 : 0 ≤ x * (1 - 2 * x) := mul_nonneg hx0 (by linarith)
    nlinarith
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)

private lemma choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : n.choose k ≤ n.descFactorial k := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact Nat.div_le_self _ _
  exact h1.trans (Nat.descFactorial_le_pow n k)


private abbrev LLLIndex (n k : ℕ) :=
  {T : Finset (Fin n) // T.card = 3} ⊕ {S : Finset (Fin n) // S.card = k}

private def lllEvent {n k : ℕ} (i : LLLIndex n k) (g : Edge n → Bool) : Prop :=
  match i with
  | Sum.inl T => ∀ e ∈ edgesIn T.1, g e = true
  | Sum.inr S => ∀ e ∈ edgesIn S.1, g e = false

private noncomputable def lllSupp {n k : ℕ} (i : LLLIndex n k) : Finset (Edge n) :=
  match i with
  | Sum.inl T => edgesIn T.1
  | Sum.inr S => edgesIn S.1

private def lllWeight {n k : ℕ} (xVal yVal : ℝ) (i : LLLIndex n k) : ℝ :=
  match i with
  | Sum.inl _ => xVal
  | Sum.inr _ => yVal

private lemma lll_prod_split {n k : ℕ} {xVal yVal : ℝ}
    (hx0 : 0 ≤ xVal) (hx1 : xVal ≤ 1) (hy0 : 0 ≤ yVal) (hy1 : yVal ≤ 1)
    (Γi : Finset (LLLIndex n k)) (N1 N2 : ℕ)
    (hN1 : (Γi.filter (fun j => j.isLeft)).card ≤ N1)
    (hN2 : (Γi.filter (fun j => j.isRight)).card ≤ N2) :
    (1 - xVal) ^ N1 * (1 - yVal) ^ N2 ≤ ∏ j ∈ Γi, (1 - lllWeight xVal yVal j) := by
  let Γ1 := Γi.filter (fun j => j.isLeft)
  let Γ2 := Γi.filter (fun j => j.isRight)
  have hdisj : Disjoint Γ1 Γ2 := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    have hL := (Finset.mem_filter.mp h1).2
    have hR := (Finset.mem_filter.mp h2).2
    cases j <;> simp at hL hR
  have hunion : Γ1 ∪ Γ2 = Γi := by
    ext j; simp only [Γ1, Γ2, Finset.mem_union, Finset.mem_filter]
    cases j <;> simp
  rw [← hunion, Finset.prod_union hdisj]
  have h1 : ∏ j ∈ Γ1, (1 - lllWeight xVal yVal j) = (1 - xVal) ^ Γ1.card := by
    calc ∏ j ∈ Γ1, (1 - lllWeight xVal yVal j)
        = ∏ _j ∈ Γ1, (1 - xVal) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hL := (Finset.mem_filter.mp hj).2
            cases j with
            | inl _ => rfl
            | inr _ => simp at hL
      _ = (1 - xVal) ^ Γ1.card := by simp
  have h2 : ∏ j ∈ Γ2, (1 - lllWeight xVal yVal j) = (1 - yVal) ^ Γ2.card := by
    calc ∏ j ∈ Γ2, (1 - lllWeight xVal yVal j)
        = ∏ _j ∈ Γ2, (1 - yVal) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hR := (Finset.mem_filter.mp hj).2
            cases j with
            | inl _ => simp at hR
            | inr _ => rfl
      _ = (1 - yVal) ^ Γ2.card := by simp
  rw [h1, h2]
  have hp1' : (1 - xVal) ^ N1 ≤ (1 - xVal) ^ Γ1.card :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hN1
  have hp2' : (1 - yVal) ^ N2 ≤ (1 - yVal) ^ Γ2.card :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hN2
  exact mul_le_mul hp1' hp2' (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)

private lemma card_subtype_k (n k : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card = k} = n.choose k := by
  have heq : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext S; simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype, heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma lll_right_neighbors_le {n k : ℕ} (Γi : Finset (LLLIndex n k)) :
    (Γi.filter (fun j => j.isRight)).card ≤ n.choose k := by
  have hsub : (Γi.filter (fun j => j.isRight)) ⊆
      Finset.univ.image (Sum.inr : {S : Finset (Fin n) // S.card = k} → LLLIndex n k) := by
    intro j hj
    have hR := (Finset.mem_filter.mp hj).2
    cases j with
    | inl _ => simp at hR
    | inr S => exact Finset.mem_image.mpr ⟨S, Finset.mem_univ S, rfl⟩
  calc (Γi.filter (fun j => j.isRight)).card
      ≤ (Finset.univ.image (Sum.inr : {S : Finset (Fin n) // S.card = k} → LLLIndex n k)).card :=
        Finset.card_le_card hsub
    _ = Fintype.card {S : Finset (Fin n) // S.card = k} := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
    _ = n.choose k := card_subtype_k n k

private lemma lll_left_neighbors_le {n k : ℕ} (i : LLLIndex n k) (U : Finset (Fin n))
    (hsupp : lllSupp i = edgesIn U) :
    ((Finset.univ.filter (fun j : LLLIndex n k => j ≠ i ∧ ¬ Disjoint (lllSupp i) (lllSupp j))).filter
      (fun j => j.isLeft)).card ≤ U.card.choose 2 * n := by
  let Γi := Finset.univ.filter (fun j : LLLIndex n k => j ≠ i ∧ ¬ Disjoint (lllSupp i) (lllSupp j))
  have hsub : (Γi.filter (fun j => j.isLeft)) ⊆
      (Finset.univ.filter (fun T' : {T' : Finset (Fin n) // T'.card = 3} =>
        ¬ Disjoint (edgesIn U) (edgesIn T'.1))).image Sum.inl := by
    intro j hj
    have hjΓ := (Finset.mem_filter.mp hj).1
    have hjL := (Finset.mem_filter.mp hj).2
    cases j with
    | inl T' =>
      have hnd := (Finset.mem_filter.mp hjΓ).2.2
      rw [hsupp] at hnd
      exact Finset.mem_image.mpr ⟨T', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩, rfl⟩
    | inr _ => simp at hjL
  calc (Γi.filter (fun j => j.isLeft)).card
      ≤ ((Finset.univ.filter (fun T' : {T' : Finset (Fin n) // T'.card = 3} =>
          ¬ Disjoint (edgesIn U) (edgesIn T'.1))).image Sum.inl).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun T' : {T' : Finset (Fin n) // T'.card = 3} =>
          ¬ Disjoint (edgesIn U) (edgesIn T'.1))).card := Finset.card_image_le
    _ ≤ U.card.choose 2 * n := count_triangles_intersecting U

private lemma erdos_1961_lll_cond_inl {n k : ℕ} {p xVal yVal : ℝ}
    (hp_def : p = 1 / (10 * Real.sqrt (n : ℝ)))
    (hx_def : xVal = 16 * p ^ 3)
    (hy_def : yVal = 1 / (2 * (n.choose k : ℝ)))
    (hn_pos : (0 : ℝ) < (n : ℝ))
    (hsq_pos : 0 < Real.sqrt (n : ℝ)) (hsq_ge10 : (10 : ℝ) ≤ Real.sqrt (n : ℝ))
    (hk_lt_n : k < n)
    (T : {T : Finset (Fin n) // T.card = 3}) :
    bProb p (lllEvent (Sum.inl T : LLLIndex n k)) ≤
      lllWeight xVal yVal (Sum.inl T : LLLIndex n k) *
        ∏ j ∈ Finset.univ.filter (fun j : LLLIndex n k =>
          j ≠ (Sum.inl T : LLLIndex n k) ∧ ¬ Disjoint (lllSupp (Sum.inl T : LLLIndex n k)) (lllSupp j)),
          (1 - lllWeight xVal yVal j) := by
  subst hp_def hx_def hy_def
  set p : ℝ := 1 / (10 * Real.sqrt (n : ℝ))
  set xVal : ℝ := 16 * p ^ 3
  set yVal : ℝ := 1 / (2 * (n.choose k : ℝ))
  have hp0 : 0 < p := by positivity
  have hnk_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk_lt_n.le
  have hxVal0 : 0 ≤ xVal := by positivity
  have hxVal1 : xVal ≤ 1 / 2 := by
    have hp_le : p ≤ 1 / 100 := by
      change 1 / (10 * Real.sqrt (n : ℝ)) ≤ 1 / 100
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    have hp3 : p ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hp0.le hp_le 3
    change 16 * p ^ 3 ≤ 1 / 2
    linarith [show (16 : ℝ) * (1 / 100 : ℝ) ^ 3 ≤ 1 / 2 by norm_num]
  have hyVal0 : 0 ≤ yVal := by positivity
  have hyVal1 : yVal < 1 := by
    change 1 / (2 * (n.choose k : ℝ)) < 1
    rw [div_lt_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk_lt_n.le
    linarith
  let Γi := Finset.univ.filter (fun j : LLLIndex n k =>
    j ≠ (Sum.inl T : LLLIndex n k) ∧ ¬ Disjoint (lllSupp (Sum.inl T : LLLIndex n k)) (lllSupp j))
  have hN2 : (Γi.filter (fun j => j.isRight)).card ≤ n.choose k := lll_right_neighbors_le Γi
  have hN1 : (Γi.filter (fun j => j.isLeft)).card ≤ 3 * n := by
    have h := lll_left_neighbors_le (k := k) (Sum.inl T) T.1 rfl
    rw [T.2] at h; simpa using h
  have hy_pow : (1 / 2 : ℝ) ≤ (1 - yVal) ^ (n.choose k) := by
    have h1 := one_sub_pow_ge hyVal0 hyVal1.le (n.choose k)
    have h2 : (n.choose k : ℝ) * yVal = 1 / 2 := by
      change (n.choose k : ℝ) * (1 / (2 * (n.choose k : ℝ))) = 1 / 2
      field_simp
    linarith
  have hx_pow : (1 / 2 : ℝ) ≤ (1 - xVal) ^ (3 * n) := by
    have h1 := one_sub_pow_ge hxVal0 (by linarith) (3 * n)
    have h2 : ((3 * n : ℕ) : ℝ) * xVal ≤ 1 / 2 := by
      push_cast
      change 3 * (n : ℝ) * (16 * (1 / (10 * Real.sqrt (n : ℝ))) ^ 3) ≤ 1 / 2
      have hsq2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hsimp : 3 * (n : ℝ) * (16 * (1 / (10 * Real.sqrt (n : ℝ))) ^ 3) =
          48 / (1000 * Real.sqrt (n : ℝ)) := by
        have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := hsq_pos.ne'
        field_simp
        nlinarith
      rw [hsimp, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hprobT : bProb p (lllEvent (Sum.inl T : LLLIndex n k)) = p ^ 3 := by
    change bProb p (fun g => ∀ e ∈ edgesIn T.1, g e = true) = p ^ 3
    rw [bProb_const_on, card_edgesIn, T.2]
    norm_num
  rw [hprobT]
  have hprod := lll_prod_split hxVal0 (by linarith) hyVal0 hyVal1.le Γi (3 * n) (n.choose k) hN1 hN2
  change p ^ 3 ≤ xVal * ∏ j ∈ Γi, (1 - lllWeight xVal yVal j)
  have h4 : (1 / 4 : ℝ) ≤ ∏ j ∈ Γi, (1 - lllWeight xVal yVal j) := by
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ (1 - xVal) ^ (3 * n) * (1 - yVal) ^ (n.choose k) :=
            mul_le_mul hx_pow hy_pow (by norm_num) (by positivity)
      _ ≤ ∏ j ∈ Γi, (1 - lllWeight xVal yVal j) := hprod
  have hx16 : xVal * (1 / 4) = 4 * p ^ 3 := by change 16 * p ^ 3 * (1 / 4) = 4 * p ^ 3; ring
  nlinarith [pow_pos hp0 3]

private lemma erdos_1961_lll_cond_inr {n k : ℕ} {p xVal yVal : ℝ}
    (hp_def : p = 1 / (10 * Real.sqrt (n : ℝ)))
    (hx_def : xVal = 16 * p ^ 3)
    (hy_def : yVal = 1 / (2 * (n.choose k : ℝ)))
    (hn_pos : (0 : ℝ) < (n : ℝ))
    (hsq_pos : 0 < Real.sqrt (n : ℝ)) (hsq_ge10 : (10 : ℝ) ≤ Real.sqrt (n : ℝ))
    (hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ))
    (hk_ge : 200 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ))
    (hk_lt_n : k < n) (hk_ge4 : 4 ≤ k)
    (S : {S : Finset (Fin n) // S.card = k}) :
    bProb p (lllEvent (Sum.inr S)) ≤
      lllWeight xVal yVal (Sum.inr S) *
        ∏ j ∈ Finset.univ.filter (fun j : LLLIndex n k =>
          j ≠ Sum.inr S ∧ ¬ Disjoint (lllSupp (Sum.inr S)) (lllSupp j)),
          (1 - lllWeight xVal yVal j) := by
  subst hp_def hx_def hy_def
  set p : ℝ := 1 / (10 * Real.sqrt (n : ℝ))
  set xVal : ℝ := 16 * p ^ 3
  set yVal : ℝ := 1 / (2 * (n.choose k : ℝ))
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by
    change 1 / (10 * Real.sqrt (n : ℝ)) < 1
    rw [div_lt_one (by positivity)]
    linarith
  have hnk_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk_lt_n.le
  have hxVal0 : 0 ≤ xVal := by positivity
  have hxVal1 : xVal ≤ 1 / 2 := by
    have hp_le : p ≤ 1 / 100 := by
      change 1 / (10 * Real.sqrt (n : ℝ)) ≤ 1 / 100
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    have hp3 : p ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hp0.le hp_le 3
    change 16 * p ^ 3 ≤ 1 / 2
    linarith [show (16 : ℝ) * (1 / 100 : ℝ) ^ 3 ≤ 1 / 2 by norm_num]
  have hyVal0 : 0 ≤ yVal := by positivity
  have hyVal1 : yVal < 1 := by
    change 1 / (2 * (n.choose k : ℝ)) < 1
    rw [div_lt_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk_lt_n.le
    linarith
  let Γi := Finset.univ.filter (fun j : LLLIndex n k =>
    j ≠ Sum.inr S ∧ ¬ Disjoint (lllSupp (Sum.inr S)) (lllSupp j))
  have hN2 : (Γi.filter (fun j => j.isRight)).card ≤ n.choose k := lll_right_neighbors_le Γi
  have hN1 : (Γi.filter (fun j => j.isLeft)).card ≤ k.choose 2 * n := by
    have h := lll_left_neighbors_le (k := k) (Sum.inr S) S.1 rfl
    rw [S.2] at h; exact h
  have hy_pow : (1 / 2 : ℝ) ≤ (1 - yVal) ^ (n.choose k) := by
    have h1 := one_sub_pow_ge hyVal0 hyVal1.le (n.choose k)
    have h2 : (n.choose k : ℝ) * yVal = 1 / 2 := by
      change (n.choose k : ℝ) * (1 / (2 * (n.choose k : ℝ))) = 1 / 2
      field_simp
    linarith
  have hprobS : bProb p (lllEvent (Sum.inr S)) = (1 - p) ^ (k.choose 2) := by
    change bProb p (fun g => ∀ e ∈ edgesIn S.1, g e = false) = (1 - p) ^ (k.choose 2)
    rw [bProb_const_on, card_edgesIn, S.2]
    simp
  rw [hprobS]
  have hprod := lll_prod_split hxVal0 (by linarith) hyVal0 hyVal1.le Γi (k.choose 2 * n) (n.choose k) hN1 hN2
  change (1 - p) ^ (k.choose 2) ≤ yVal * ∏ j ∈ Γi, (1 - lllWeight xVal yVal j)
  have hLHS : (1 - p) ^ (k.choose 2) ≤ Real.exp (-p * (k.choose 2 : ℝ)) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc (1 - p) ^ (k.choose 2)
        ≤ (Real.exp (-p)) ^ (k.choose 2) := pow_le_pow_left₀ (by linarith) h1 _
      _ = Real.exp ((k.choose 2 : ℝ) * (-p)) := (Real.exp_nat_mul (-p) (k.choose 2)).symm
      _ = Real.exp (-p * (k.choose 2 : ℝ)) := by ring_nf
  have hExp_x : Real.exp (-(p / 2) * (k.choose 2 : ℝ)) ≤ (1 - xVal) ^ (k.choose 2 * n) := by
    have h1 : Real.exp (-2 * xVal) ≤ 1 - xVal := one_sub_ge_exp_neg_two hxVal0 hxVal1
    have h2 : Real.exp (-2 * xVal * ((k.choose 2 * n : ℕ) : ℝ)) ≤ (1 - xVal) ^ (k.choose 2 * n) := by
      calc Real.exp (-2 * xVal * ((k.choose 2 * n : ℕ) : ℝ))
          = Real.exp (((k.choose 2 * n : ℕ) : ℝ) * (-2 * xVal)) := by ring_nf
        _ = (Real.exp (-2 * xVal)) ^ (k.choose 2 * n) := Real.exp_nat_mul _ _
        _ ≤ (1 - xVal) ^ (k.choose 2 * n) := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
    have h2xn : 2 * xVal * (n : ℝ) ≤ p / 2 := by
      have hsq2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hsimp : 2 * xVal * (n : ℝ) = (32 / 100 : ℝ) * p := by
        change 2 * (16 * (1 / (10 * Real.sqrt (n : ℝ))) ^ 3) * (n : ℝ) =
          (32 / 100 : ℝ) * (1 / (10 * Real.sqrt (n : ℝ)))
        have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := hsq_pos.ne'
        field_simp
        nlinarith
      rw [hsimp]
      linarith
    have hexp_le : -(p / 2) * (k.choose 2 : ℝ) ≤ -2 * xVal * ((k.choose 2 * n : ℕ) : ℝ) := by
      push_cast
      have hk2_nn : (0 : ℝ) ≤ (k.choose 2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact (Real.exp_le_exp.mpr hexp_le).trans h2
  have h4choose : 4 * (n.choose k : ℝ) ≤ Real.exp ((p / 2) * (k.choose 2 : ℝ)) := by
    have hch_le : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast choose_le_pow_self n k
    have h4n : 4 * (n.choose k : ℝ) ≤ Real.exp (2 + (k : ℝ) * Real.log (n : ℝ)) := by
      calc 4 * (n.choose k : ℝ)
          ≤ 4 * (n : ℝ) ^ k := by linarith only [hch_le]
        _ ≤ Real.exp 2 * (n : ℝ) ^ k := by
            have h4e2 : (4 : ℝ) ≤ Real.exp 2 := by
              have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              nlinarith only [h1, h2]
            exact mul_le_mul_of_nonneg_right h4e2 (by positivity)
        _ = Real.exp 2 * Real.exp ((k : ℝ) * Real.log (n : ℝ)) := by
            rw [Real.exp_nat_mul, Real.exp_log hn_pos]
        _ = Real.exp (2 + (k : ℝ) * Real.log (n : ℝ)) := (Real.exp_add _ _).symm
    have hk2_lb : ((k : ℝ) * ((k : ℝ) - 1)) / 2 = (k.choose 2 : ℝ) := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
      have hcast : ((k * (k - 1) / 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
        exact Nat.cast_div heven (by norm_num)
      rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hk_sub1 : 100 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ 100 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by nlinarith only [hsq_ge10, hlog_ge2]
      linarith only [hk_ge, this]
    have hpk2 : 2 + (k : ℝ) * Real.log (n : ℝ) ≤ (p / 2) * (k.choose 2 : ℝ) := by
      rw [← hk2_lb]
      have h1 : (p / 2) * ((k : ℝ) * ((k : ℝ) - 1) / 2) =
          (k : ℝ) * ((k : ℝ) - 1) / (40 * Real.sqrt (n : ℝ)) := by
        change (1 / (10 * Real.sqrt (n : ℝ)) / 2) * ((k : ℝ) * ((k : ℝ) - 1) / 2) = _
        ring
      rw [h1, le_div_iff₀ (by positivity)]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h2 : 100 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) * (k : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
        have := mul_le_mul_of_nonneg_left hk_sub1 hk_nn
        linarith only [this]
      have h3 : (2 : ℝ) * (40 * Real.sqrt (n : ℝ)) ≤ 60 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) * (k : ℝ) := by
        have hk_ge4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge4
        have hlk : (8 : ℝ) ≤ Real.log (n : ℝ) * (k : ℝ) := by nlinarith only [hlog_ge2, hk_ge4R]
        have hmul := mul_le_mul_of_nonneg_left hlk hsq_pos.le
        have hassoc : Real.sqrt (n : ℝ) * (Real.log (n : ℝ) * (k : ℝ)) =
            Real.sqrt (n : ℝ) * Real.log (n : ℝ) * (k : ℝ) := by ring
        have h60 : 60 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) * (k : ℝ) =
            60 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) * (k : ℝ)) := by ring
        linarith only [hmul, hassoc, h60, hsq_pos]
      have hdist : (2 + (k : ℝ) * Real.log (n : ℝ)) * (40 * Real.sqrt (n : ℝ)) =
          2 * (40 * Real.sqrt (n : ℝ)) + 40 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) * (k : ℝ) := by ring
      rw [hdist]
      linarith only [h2, h3]
    exact h4n.trans (Real.exp_le_exp.mpr hpk2)
  have hRHS_step : Real.exp (-p * (k.choose 2 : ℝ)) ≤ yVal * ((1 - xVal) ^ (k.choose 2 * n) * (1 - yVal) ^ (n.choose k)) := by
    have hy_half : yVal * (1 / 2) = 1 / (4 * (n.choose k : ℝ)) := by
      change (1 / (2 * (n.choose k : ℝ))) * (1 / 2) = _; ring
    have hexp_inv : Real.exp (-(p / 2) * (k.choose 2 : ℝ)) ≤ 1 / (4 * (n.choose k : ℝ)) := by
      rw [show -(p / 2) * (k.choose 2 : ℝ) = -((p / 2) * (k.choose 2 : ℝ)) by ring, Real.exp_neg,
        one_div]
      exact inv_anti₀ (by positivity) h4choose
    have hsplit_exp : Real.exp (-p * (k.choose 2 : ℝ)) =
        Real.exp (-(p / 2) * (k.choose 2 : ℝ)) * Real.exp (-(p / 2) * (k.choose 2 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit_exp]
    calc Real.exp (-(p / 2) * (k.choose 2 : ℝ)) * Real.exp (-(p / 2) * (k.choose 2 : ℝ))
        ≤ (1 / (4 * (n.choose k : ℝ))) * (1 - xVal) ^ (k.choose 2 * n) :=
          mul_le_mul hexp_inv hExp_x (Real.exp_pos _).le (by positivity)
      _ = yVal * ((1 - xVal) ^ (k.choose 2 * n) * (1 / 2)) := by rw [← hy_half]; ring
      _ ≤ yVal * ((1 - xVal) ^ (k.choose 2 * n) * (1 - yVal) ^ (n.choose k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_pow (pow_nonneg (by linarith) _)) hyVal0
  exact hLHS.trans (hRHS_step.trans (mul_le_mul_of_nonneg_left hprod hyVal0))

private lemma erdos_1961_graph_props {n k : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (hsq_pos : 0 < Real.sqrt (n : ℝ)) (hlog_pos : 0 < Real.log (n : ℝ))
    (hk_le201 : (k : ℝ) ≤ 201 * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
    (hk_lt_n : k < n)
    (g : Edge n → Bool) (hg : ∀ i : LLLIndex n k, ¬ lllEvent i g) :
    let G := toGraph g
    G.cliqueNum = 2 ∧
      (1 / 250 : ℝ) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
  intro G
  have hcf3 : G.CliqueFree 3 := by
    intro T hT
    rw [SimpleGraph.isNClique_iff] at hT
    apply hg (Sum.inl ⟨T, hT.2⟩)
    intro ⟨e, he⟩ heT
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      have hu : u ∈ T := mem_edgesIn.mp heT u (Sym2.mem_mk_left u v)
      have hv : v ∈ T := mem_edgesIn.mp heT v (Sym2.mem_mk_right u v)
      obtain ⟨h', htrue⟩ := hT.1 hu hv huv
      exact htrue
  have hno_indep : ∀ S : Finset (Fin n), S.card = k → ¬ G.IsIndepSet (S : Set (Fin n)) := by
    intro S hSk hSind
    apply hg (Sum.inr ⟨S, hSk⟩)
    intro ⟨e, he⟩ heS
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      have hu : u ∈ S := mem_edgesIn.mp heS u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := mem_edgesIn.mp heS v (Sym2.mem_mk_right u v)
      cases hb : g ⟨s(u, v), he⟩ with
      | false => rfl
      | true => exact (hSind hu hv huv ⟨he, hb⟩).elim
  have hclique2 : G.cliqueNum = 2 := by
    have hle2 : G.cliqueNum ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
      rw [SimpleGraph.isNClique_iff] at hC
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ C.card)
      exact hcf3 T ⟨hC.1.subset (Finset.coe_subset.mpr hTsub), hTcard⟩
    have hge2 : 2 ≤ G.cliqueNum := by
      obtain ⟨S, _, hSk⟩ := Finset.exists_subset_card_eq (n := k) (s := (Finset.univ : Finset (Fin n)))
        (by simpa using hk_lt_n.le)
      have hnot := hno_indep S hSk
      unfold SimpleGraph.IsIndepSet Set.Pairwise at hnot
      push Not at hnot
      obtain ⟨u, _, v, _, huv, hadj⟩ := hnot
      have hcl : G.IsClique ({u, v} : Finset (Fin n)) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hab rfl).elim
      have hle := hcl.card_le_cliqueNum
      rwa [Finset.card_pair huv] at hle
    omega
  have hchi_lb : (1 / 250 : ℝ) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
    have hnk := chromaticNumber_mul_indep_ge G hno_indep
    have hnkR : (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * (k : ℝ) := by exact_mod_cast hnk
    have hsq2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    rw [div_le_iff₀ hlog_pos]
    have h1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) ≤
        (G.chromaticNumber.toNat : ℝ) * (201 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
      rw [hsq2]
      exact hnkR.trans (mul_le_mul_of_nonneg_left hk_le201 (Nat.cast_nonneg _))
    have h2 : Real.sqrt (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * (201 * Real.log (n : ℝ)) := by
      have h1' : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) ≤
          ((G.chromaticNumber.toNat : ℝ) * (201 * Real.log (n : ℝ))) * Real.sqrt (n : ℝ) := by
        linarith only [h1]
      exact le_of_mul_le_mul_right h1' hsq_pos
    have hchi_nn : (0 : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * Real.log (n : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) hlog_pos.le
    linarith only [h2, hchi_nn]
  exact ⟨hclique2, hchi_lb⟩

private lemma exists_erdos_1961_graph (n : ℕ) (hn100 : 100 ≤ n)
    (hratio : Real.log (n : ℝ) / Real.sqrt (n : ℝ) < 1 / 400) :
    ∃ G : SimpleGraph (Fin n), G.cliqueNum = 2 ∧
      (1 / 250 : ℝ) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_ge10 : (10 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast hn100
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have he2 : Real.exp 2 ≤ (n : ℝ) := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h3 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 9 ≤ n)
      nlinarith [Real.exp_pos 1]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 2) he2
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let p : ℝ := 1 / (10 * Real.sqrt (n : ℝ))
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by
    change 1 / (10 * Real.sqrt (n : ℝ)) < 1
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = ⌈200 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)⌉₊ := ⟨_, rfl⟩
  have hk_ge : 200 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ) := by
    rw [hk_def]; exact Nat.le_ceil _
  have hk_lt : (k : ℝ) < 200 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) + 1 := by
    rw [hk_def]; exact Nat.ceil_lt_add_one (by positivity)
  have hk_le201 : (k : ℝ) ≤ 201 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    linarith
  have hk_lt_n : k < n := by
    have h1 : 201 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) < (n : ℝ) := by
      have h2 : Real.log (n : ℝ) < Real.sqrt (n : ℝ) / 400 := by
        rw [div_lt_iff₀ hsq_pos] at hratio; linarith
      have h3 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith
    have h4 : (k : ℝ) < (n : ℝ) := lt_of_le_of_lt hk_le201 h1
    exact_mod_cast h4
  have hk_ge4 : 4 ≤ k := by
    have : (4 : ℝ) ≤ (k : ℝ) := by nlinarith
    exact_mod_cast this
  let xVal : ℝ := 16 * p ^ 3
  let yVal : ℝ := 1 / (2 * (n.choose k : ℝ))
  have hnk_pos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk_lt_n.le
  have hxVal0 : 0 ≤ xVal := by positivity
  have hxVal1 : xVal ≤ 1 / 2 := by
    have hp_le : p ≤ 1 / 100 := by
      change 1 / (10 * Real.sqrt (n : ℝ)) ≤ 1 / 100
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    have hp3 : p ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hp0.le hp_le 3
    change 16 * p ^ 3 ≤ 1 / 2
    linarith [show (16 : ℝ) * (1 / 100 : ℝ) ^ 3 ≤ 1 / 2 by norm_num]
  have hyVal0 : 0 ≤ yVal := by positivity
  have hyVal1 : yVal < 1 := by
    change 1 / (2 * (n.choose k : ℝ)) < 1
    rw [div_lt_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk_lt_n.le
    linarith
  have hx0 : ∀ i : LLLIndex n k, 0 ≤ lllWeight xVal yVal i := fun i => by
    cases i <;> assumption
  have hx1 : ∀ i : LLLIndex n k, lllWeight xVal yVal i < 1 := fun i => by
    cases i
    · change xVal < 1; linarith
    · exact hyVal1
  have hdep : ∀ (i : LLLIndex n k) g₁ g₂,
      (∀ e ∈ lllSupp i, g₁ e = g₂ e) → (lllEvent i g₁ ↔ lllEvent i g₂) := by
    intro i g₁ g₂ h
    cases i with
    | inl T => exact forall₂_congr fun e he => by rw [h e he]
    | inr S => exact forall₂_congr fun e he => by rw [h e he]
  have hlll : ∀ i : LLLIndex n k, bProb p (lllEvent i) ≤
      lllWeight xVal yVal i *
        ∏ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (lllSupp i) (lllSupp j)),
          (1 - lllWeight xVal yVal j) := by
    intro i
    cases i with
    | inl T => exact erdos_1961_lll_cond_inl rfl rfl rfl hn_pos hsq_pos hsq_ge10 hk_lt_n T
    | inr S => exact erdos_1961_lll_cond_inr rfl rfl rfl hn_pos hsq_pos hsq_ge10 hlog_ge2 hk_ge hk_lt_n hk_ge4 S
  -- Extract the avoiding graph G!
  let Γ : LLLIndex n k → Finset (LLLIndex n k) := fun i =>
    Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (lllSupp i) (lllSupp j))
  have hΓ : ∀ i j : LLLIndex n k, j ≠ i → ¬ Disjoint (lllSupp i) (lllSupp j) → j ∈ Γ i := by
    intro i j hji hnd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hnd⟩
  obtain ⟨g, hg⟩ := lovasz_local_lemma hp0 hp1 (lllEvent (n := n) (k := k)) lllSupp hdep
    Γ hΓ (lllWeight xVal yVal) hx0 hx1 hlll
  exact ⟨toGraph g, erdos_1961_graph_props hn_pos hsq_pos hlog_pos hk_le201 hk_lt_n g hg⟩


end Helpers

/--
Erdős [Er61d] proved that for every (large) $n$ there is a graph on $n$ vertices with
$\omega(G) = 2$ and
$$\chi(G) \gg \frac{n^{1/2}}{\log n},$$
whence $f(n) \gg n^{1/2}/\log n$.
-/
public theorem erdos_627.variants.erdos_1961 :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      G.cliqueNum = 2 ∧
        c * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
  refine ⟨1 / 250, by norm_num, ?_⟩
  -- Need n large enough so that:
  -- 1) 10 ≤ n, 2 ≤ log n
  -- 2) 201 * √n * log n < n  (so k ≤ n and k ≤ 201 * √n * log n)
  -- 3) 4 * (n^k) ≤ exp(p * k*(k-1) / 4)
  have htend_ratio : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
      exact this.tendsto_div_nhds_zero
    have h2 := h1.comp tendsto_natCast_atTop_atTop
    refine h2.congr (fun n => ?_)
    simp [Real.sqrt_eq_rpow]
  have he_small : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / Real.sqrt (n : ℝ) < 1 / 400 :=
    htend_ratio.eventually (gt_mem_nhds (by norm_num))
  have he_n : ∀ᶠ n : ℕ in atTop, 100 ≤ n := eventually_ge_atTop 100
  filter_upwards [he_small, he_n] with n hratio hn100
  exact exists_erdos_1961_graph n hn100 hratio

end Erdos627
