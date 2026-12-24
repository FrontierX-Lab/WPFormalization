import Papers.WP.Proof.Spectral.FixedEnergy.IntersectingWaistRecording
import Papers.WP.Proof.Spectral.FixedEnergy.DisjointWaistMoments

/-! Literal square decomposition of the actual pants catalogue in (V.3). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open Set Filter MeasureTheory WP WP.External
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking
open WP.V5.Critical.DisjointPants WP.RandomGeometry
open scoped Classical ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)

include AC in
/-- The diagonal, original disjoint pairs, and original intersecting pairs
partition the full ordered square of the physical pants-waist count. -/
theorem pants_waist_count_sq_decomposition {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    H.pantsCount X L ^ 2 = H.pantsCount X L +
      windowCount T X L (fun _ : Fin 2 => Ioc 0 L) +
      Nat.card (IntersectingPantsPair T X L) := by
  let U := H.OrderedPlanarTuple X 2 L 2
  let p (γ : U) := T.disjoint (γ.val 0) (γ.val 1)
  let eI : {γ : U // ¬p γ} ≃ IntersectingPantsPair T X L := {
    toFun := fun γ => ⟨γ.val.val,γ.val.property.2,γ.val.property.1,γ.property⟩
    invFun := fun γ => ⟨⟨γ.val,γ.property.2.1,γ.property.1⟩,γ.property.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hp (γ : U) :
      p γ ↔ ∀ i j : Fin 2, i ≠ j → T.disjoint (γ.val i) (γ.val j) := by
    constructor
    · intro hd i j hij
      have hneq : γ.val 0 ≠ γ.val 1 := γ.property.1.ne (by decide)
      have hsym := (AC.disjoint_iff g n X (γ.val 1) (γ.val 0) hneq.symm).mpr
        ((AC.disjoint_iff g n X (γ.val 0) (γ.val 1) hneq).mp hd).symm
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hd
      · exact hsym
      · exact (hij rfl).elim
    · intro h
      exact h 0 1 (by decide)
  let eD : {γ : U // p γ} ≃
      {γ : OrderedTuple T (r:=2) X L // ∀ i, H.length (γ.val.val i) ∈ Ioc 0 L} := {
    toFun := fun γ => ⟨⟨γ.val,(hp γ.val).mp γ.property⟩,fun i =>
      ⟨H.length_pos _, ((H.mem_shortPlanar X 2 L _).mp (γ.val.property.2 i)).1⟩⟩
    invFun := fun γ => ⟨γ.val.val,(hp γ.val.val).mpr γ.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hd : Nat.card {γ : U // p γ} = windowCount T X L (fun _ : Fin 2 => Ioc 0 L) :=
    Nat.card_congr eD
  have hi := Nat.card_congr eI
  let N := H.pantsCount X L
  have hparts : Nat.card U = windowCount T X L (fun _ : Fin 2 => Ioc 0 L) +
      Nat.card (IntersectingPantsPair T X L) := by
    rw [←hd,←hi,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    have hc : Fintype.card {γ : U // p γ} ≤ Fintype.card U :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [Fintype.card_subtype_compl]
    omega
  have hN : N ^ 2 = N + N.descFactorial 2 := by
    rw [show (2 : ℕ) = 1+1 by decide,Nat.descFactorial_succ,Nat.descFactorial_one]
    cases N with
    | zero => decide
    | succ n => simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]; ring
  change N ^ 2 = N + _ + _
  have ht : Nat.card U = N.descFactorial 2 := H.orderedPantsTuple_card X L 2
  omega

include AC in
/-- Measurability is obtained by the literal decomposition, on the same
normalized WP measurable source as the first and disjoint moment terms. -/
theorem intersecting_pants_pair_count_measurable
    (MI : MirzakhaniIntegration G H T) {g n : ℕ} (hg : 1 ≤ g) (L : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => Nat.card (IntersectingPantsPair T X L)) := by
  have hN := H.measurable_pantsCount (g:=g) (n:=n) L
  have hD : Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      windowCount T X L (fun _ : Fin 2 => Ioc 0 L)) :=
    (MeasurableEmbedding.natCast (α:=ℝ≥0∞)).measurable_comp_iff.mp
      (windowCount_measurable T MI hg (r:=2) (by decide) L (fun _ => Ioc 0 L)
        (fun _ => measurableSet_Ioc) (fun _ _ hs => ⟨hs.1.le,hs.2⟩))
  have he (X : G.Moduli g n (fun _ => 0)) :
      Nat.card (IntersectingPantsPair T X L) = H.pantsCount X L ^ 2 -
        (H.pantsCount X L + windowCount T X L (fun _ : Fin 2 => Ioc 0 L)) := by
    rw [pants_waist_count_sq_decomposition A T AC X L]
    omega
  simp_rw [he]
  exact (hN.pow_const 2).sub (hN.add hD)

end WP.V5.Stage1.FixedEnergy
