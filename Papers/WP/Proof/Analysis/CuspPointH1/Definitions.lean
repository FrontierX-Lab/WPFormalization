import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.ActualEnergyTargets

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspPointH1
open MeasureTheory Set
open WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- Fixed ORIGINAL Euclidean disk in the existing real-product coordinates.
This uses x²+y², independently of the ambient product's max norm. -/
def unitDisk:Set Plane:={p|p.1^2+p.2^2<1}

def puncturedUnitDisk:Set Plane:=unitDisk\{0}

/-- Literal W^{1,2}, with the existing original compact C-infinity IBP
weak derivatives. No geometric norm/extension estimate is a field. -/
def IsWeakH1 (Omega:Set Plane) (f:Plane→ℂ):Prop:=
  MemLp f 2 (volume.restrict Omega) ∧
    ∃gx gy:Plane→ℂ,MemLp gx 2 (volume.restrict Omega) ∧
      MemLp gy 2 (volume.restrict Omega) ∧ WeakGradientOn Omega f gx gy

/-- UNINHABITED prior candidate: the standard single-point removability for
W^{1,2} on ONE fixed disk. It contains no actual surface, cusp, source,
metric, comparison, H1-energy identity, eigenvalue, minmax or count conclusion. -/
def FixedDiskPointRemovabilityTarget:Prop:=
  ∀f:Plane→ℂ,IsWeakH1 puncturedUnitDisk f→IsWeakH1 unitDisk f

end WP.V5.Spectral.CuspPointH1
