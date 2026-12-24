import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLogarithmicFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalBasisStable
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneOpenPowerFrame

/-! Local bases supply actual frames with all pullback columns specified. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open ArbitraryLogarithmic

variable {R T : Type} [CommRing R] [CommRing T] [IsLocalRing R] [Algebra ℂ R]
    {g n d r : ℕ} {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)) (hr : 2 < 2 * g + n)

def SectionBasis.powerFrame (hd : 2 ≤ d) (x : SectionBasis F d r) : PowerFrame F d r :=
  frameOfPulls F d x.val (fun v => SectionBasis.stable (F := F) v hr hd x)

def SectionBasis.specialize (hd : 2 ≤ d) (x : SectionBasis F d r) :
    SectionBasis (cartesianStableFamily F t) d r := (x.powerFrame hr hd).basis t

theorem SectionBasis.specialize_val (hd : 2 ≤ d) (x : SectionBasis F d r) (j : Fin r) :
    (x.specialize t hr hd).val j = pull F t (x.val j) := rfl

def Triple.frame (x : Triple F) : TripleFrame F :=
  ⟨x.dim₂, x.dim₃, x.dim₄, x.two.powerFrame hr le_rfl, x.three.powerFrame hr (by decide),
    x.four.powerFrame hr (by decide)⟩

def Triple.specialize (x : Triple F) : Triple (cartesianStableFamily F t) :=
  (x.frame hr).read t

theorem Triple.frame_read (x : Triple F) :
    (x.frame hr).read t = x.specialize t hr := rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne
