import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkBridge
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphFunction
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointTransport

/-! Local readout on any moving family in an arbitrary trivialization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)


open WP.Geometry.ModuleHomSheaf.UnitPullback Position
open Deligne.Adjunction

local notation "Pbk" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

namespace LocalRead


variable {hr : 2 < 2 * g + n} {Q : Pieces Z e} (i : Index Z)
    {X U : Scheme.{0}} (m : U ⟶ (Q.family i).base) (a : U ⟶ X) {N : X.Modules}

def scalar (I : letI := reduced_piece Q i
    (Pbk m).obj (conormal (mark hr (Q.family i))) ≅ (Pbk a).obj N)
    (E : (Pbk a).obj N ≅ unit U) : Γ(U,⊤) :=
  letI := reduced_piece Q i
  unitCoefficient (E.inv ≫ Omega.value (change hr ((Q i).frames 0)) I)

theorem scalar_zero (I : letI := reduced_piece Q i
    (Pbk m).obj (conormal (mark hr (Q.family i))) ≅ (Pbk a).obj N)
    (E : (Pbk a).obj N ≅ unit U) {V : Scheme.{0}} (v : V ⟶ U) :
    letI := reduced_piece Q i
    v.appTop (scalar (hr := hr) i m a I E) = 0 ↔
      critical (drop hr (Q.family i)) (v ≫ m) := by
  let _ := reduced_piece Q i
  rw [scalar, Derivative.pullback_zero_iff, Functor.map_comp]
  rw [← cancel_epi ((Pbk v).map E.hom),comp_zero,← Functor.map_comp_assoc]
  rw [show E.hom ≫ _ = _ from E.hom_inv_id,CategoryTheory.Functor.map_id,Category.id_comp,
    Omega.value_zero]
  exact change_zero (A := Q.family i) hr ((Q i).frames 0) (v ≫ m)

end LocalRead

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
