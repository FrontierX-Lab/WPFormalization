import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailSplit
import Papers.WP.Proof.Geometry.Node.ActualProjectiveLineThreePointNormalization

/-! Normalize the exceptional fibre to the ordered complex trinion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Tail

open WP.Geometry.Prestable Clutch.Contract
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

variable {S : Scheme.{0}} {g n : ℕ} {F : StableMarkedCurveFamily S g n}
    {D : StableMarkedCurveFamily S 0 3} {G : StableMarkedCurveFamily S g (n + 1)} {t : Fin n}

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open SepTree.Cutting StableMarkedFamilyOver

variable {K : Type} [Field K]
local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)
local notation "L" => projectiveLine K
local notation "π" => NonzeroProjectiveLine.lineStructureMorphism K
local notation "C" => complexTrinionStableFamily (𝟙 (pt ℂ))


private theorem triple {T : Type*} (u v b : T)
    (huv : u ≠ v) (hub : u ≠ b) (hvb : v ≠ b) :
    Function.Injective ![u,b,v] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [huv, hub, hvb, huv.symm, hub.symm, hvb.symm]

private theorem switch_zero {T : Type*} (x y z : T) :
    ![x,z,y] 0 = ![x,y,z] 0 := rfl

private theorem switch_one {T : Type*} (x y z : T) :
    ![x,z,y] 1 = ![x,y,z] 2 := rfl

private theorem switch_two {T : Type*} (x y z : T) :
    ![x,z,y] 2 = ![x,y,z] 1 := rfl

set_option maxHeartbeats 1200000 in
-- Check the fibre comparison and reorder exactly the three distinguished sections.
theorem ordered_points (a : pt K ⟶ pt ℂ) (u v b : pt K ⟶ L)
    (hu : u ≫ π = 𝟙 _) (hv : v ≫ π = 𝟙 _) (hb : b ≫ π = 𝟙 _)
    (huv : u ≠ v) (hub : u ≠ b) (hvb : v ≠ b) :
    let T := cartesianStableFamily C a
    ∃ e : T.prestable.curve ≅ L, e.hom ≫ π = T.prestable.projection ∧
      T.prestable.marks 0 ≫ e.hom = u ∧ T.prestable.marks 1 ≫ e.hom = v ∧
      T.prestable.marks 2 ≫ e.hom = b := by
  intro T
  let s : Fin 3 → (pt K ⟶ L) := ![u,b,v]
  have hs (i : Fin 3) : s i ≫ π = 𝟙 _ := by
    fin_cases i
    · exact hu
    · exact hb
    exact hv
  have hi : Function.Injective s := triple u v b huv hub hvb
  obtain ⟨e,⟨he,hm⟩,_⟩ := original_projectiveLine_three_point_normalization K s hs hi
  let h : MarkedFamilyIso T.prestable.projection π T.prestable.marks
    (complexTrinionProjectiveMarks K) := complexTrinionGeometricFibreMarkedIso (𝟙 _) K a
  refine ⟨h.iso ≪≫ e.symm,?_,?_,?_,?_⟩
  · have he' : e.inv ≫ π = π := by
      calc
        _ = e.inv ≫ e.hom ≫ π := congrArg (e.inv ≫ ·) he.symm
        _ = π := e.inv_hom_id_assoc _
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, he', h.hom_over]
  · apply (cancel_mono e.hom).mp
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
      e.inv_hom_id, Category.comp_id, h.marks]
    exact (switch_zero (affinePoint K 0) (affinePoint K 1) (infinityPoint K)).trans
      (hm 0).symm
  · apply (cancel_mono e.hom).mp
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
      e.inv_hom_id, Category.comp_id, h.marks]
    exact (switch_one (affinePoint K 0) (affinePoint K 1) (infinityPoint K)).trans
      (hm 2).symm
  apply (cancel_mono e.hom).mp
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    e.inv_hom_id, Category.comp_id, h.marks]
  exact (switch_two (affinePoint K 0) (affinePoint K 1) (infinityPoint K)).trans
      (hm 1).symm

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Tail
