import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkTestRing
/-! An affine kernel test detects global factorization when the image lies in the test open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.MarkTest


variable {T X : Scheme.{0}} [X.IsSeparated] (a : T ⟶ X) [QuasiCompact a]
    {U : X.affineOpens}

theorem kernel (ha : ⊤ ≤ a ⁻¹ᵁ U.val) (I : X.IdealSheafData)
    (h : I.ideal U ≤ a.ker.ideal U) : I ≤ a.ker := by
  change I ≤ ofIdeals (fun V => RingHom.ker (a.app V).hom)
  apply le_ofIdeals_iff.mpr
  intro V y hy
  let W : X.affineOpens := ⟨V.val ⊓ U.val, V.property.inf U.property⟩
  have hw : W ≤ U := show V.val ⊓ U.val ≤ U.val from inf_le_right
  have hv : W ≤ V := show V.val ⊓ U.val ≤ V.val from inf_le_left
  have hle : I.ideal W ≤ a.ker.ideal W := by
    rw [← I.map_ideal hw, ← a.ker.map_ideal hw]
    exact Ideal.map_mono h
  let b := (X.presheaf.map (homOfLE (show W.val ≤ V.val from hv)).op).hom
  have hy' : b y ∈ I.ideal W := by
    rw [← I.map_ideal hv]
    exact Ideal.mem_map_of_mem _ hy
  have hz := hle hy'
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hz
  have ht : a ⁻¹ᵁ W.val = a ⁻¹ᵁ V.val :=
    le_antisymm (a.preimage_mono hv) (fun z h => ⟨h, ha (show z ∈ (⊤ : T.Opens) from trivial)⟩)
  let e := (eqToIso ht).op
  apply (ConcreteCategory.bijective_of_isIso (T.presheaf.mapIso e).hom).1
  change (T.presheaf.mapIso e).hom (a.app V.val y) = _
  rw [map_zero]
  have he := ConcreteCategory.congr_hom
    (a.naturality (homOfLE (show W.val ≤ V.val from hv)).op) y
  exact he.symm.trans hz

end WP.AlgebraicGeometry.MarkedCurves.Deligne.MarkTest
