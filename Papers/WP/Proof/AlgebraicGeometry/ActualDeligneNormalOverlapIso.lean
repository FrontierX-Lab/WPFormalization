import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalAnalyticCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDeterminant
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalJoinedSquare

/-! The commutative square of stable fibres as a square of marked isomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable Retained.Valuation
open ComplexEtale ComplexEtale.Forget Pieces Clutch.Contract
open Filter
open scoped _root_.Topology
local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Normal
variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
def dropAt (H : DropSystem g n) (Q : Pieces Z e) (i : Index Z) :
    Drop (Q.family i).family := by
  let _ := reduced_piece Q i
  exact H.obj (Q.family i)

theorem old_square {A B : StableMarkedCurveFamily (pt ℂ) g (n + 1)}
    {D E : StableMarkedCurveFamily (pt ℂ) g n}
    {h : HasFiniteGeometricAutomorphisms (Relative.retained A 0)}
    {k : HasFiniteGeometricAutomorphisms (Relative.retained B 0)}
    (a : A ⟶ B) (b : D ⟶ E)
    (l : D ≅ kept A 0 h) (r : E ≅ kept B 0 k)
    (he : a.iso.hom ≫ r.inv.iso.hom = l.inv.iso.hom ≫ b.iso.hom) :
    l ≪≫ oldIso 0 h k (asFamilyIso a) = asFamilyIso b ≪≫ r := by
  apply Iso.ext_inv
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  change a.iso.inv ≫ l.inv.iso.hom = r.inv.iso.hom ≫ b.iso.inv
  apply (cancel_epi a.iso.hom).mp
  rw [Iso.hom_inv_id_assoc,← Category.assoc,he,Category.assoc,Iso.hom_inv_id,Category.comp_id]

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
