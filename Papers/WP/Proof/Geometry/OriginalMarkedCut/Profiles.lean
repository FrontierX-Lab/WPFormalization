import Papers.WP.Proof.Geometry.OriginalMarkedCut.Orientation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped UpperHalfPlane MatrixGroups BigOperators ENNReal
namespace WP.V5.Stage1.OriginalMarkedCut
open Set MeasureTheory WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable {k n : ℕ} (κ : Fin k→Classes.Primitive l.group) (hi : Function.Injective κ)
  (hs : ∀i,Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (β : Fin n≃ParabolicCuspClass l.group)
local notation "HF" => CoherentLift.source_lift_finite_area B.surface hc l
local notation "E" => CoherentLift.sourceIsometry B.surface hc l

local notation "D" => cutData B hc l κ hi hs hd β
local notation "P" a:max => pieceAt B hc l κ hi hs hd β a
local notation "A₀" => CompleteFiniteType.completeBorderedGeometry l.group HF

include β in
/-- Genuine ambient genus is identified from the SAME physical area and
actual ambient cusp labelling; no desired cut genus equality is a premise. -/
theorem ambient_true_genus (hcusps : B.cusps=n) (hboundary : B.boundaries=0) :
    (A₀).genus=B.genus := by
  have harea : (A₀).surface.area univ=B.surface.area univ := by
    have h := (CoherentLift.sourceIsometry_area B.surface hc l).measure_preimage
      (s:=univ) MeasurableSet.univ
    rw [CompleteFiniteType.completeBorderedGeometry_area]
    rw [Set.preimage_univ] at h
    exact h
  rw [(A₀).gauss_bonnet,B.gauss_bonnet] at harea
  have hr := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp harea
  have hχ : (A₀).negativeEuler=B.negativeEuler := by
    have : ((A₀).negativeEuler:ℝ)=(B.negativeEuler:ℝ) := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hn : (A₀).cusps=n := by
    change Nat.card (ParabolicCuspClass l.group)=n
    exact (Nat.card_congr β).symm.trans (by simp)
  have hb := CompleteFiniteType.completeBorderedGeometry_boundaries_zero l.group HF
  have he := (A₀).euler_eq
  have heB := B.euler_eq
  rw [hχ,hn,hb] at he
  omega

theorem cut_stable (a : Fin (D).components) : WP.Stable ((D).genus a) ((D).boundaryCount a) :=
  FiniteCut.MarkedCut.cut_stable l.group κ hi hs hd HF β a

theorem cut_connected : (D).ConnectedWithin Finset.univ :=
  FiniteCut.MarkedCut.cut_connected l.group κ hi hs hd HF β

theorem cut_euler (hcusps : B.cusps=n) (hboundary : B.boundaries=0) :
    (∑a : Fin (D).components,(D).genus a)+k+1=B.genus+(D).components := by
  have he := FiniteCut.MarkedCut.cut_euler l.group κ hi hs hd HF β
  rwa [ambient_true_genus B hc l β hcusps hboundary] at he

/-- SAME physical area partition, now on the ORIGINAL source, including
full formal-side multiplicity and actual cusp labels. -/
theorem area_partition : B.surface.area univ=∑a : Fin (D).components,(P a).model.surface.area univ := by
  have harea : (A₀).surface.area univ=B.surface.area univ := by
    have h := (CoherentLift.sourceIsometry_area B.surface hc l).measure_preimage
      (s:=univ) MeasurableSet.univ
    rw [CompleteFiniteType.completeBorderedGeometry_area]
    rw [Set.preimage_univ] at h
    exact h
  rw [←harea,FiniteCut.MarkedCut.area_partition l.group κ hi hs hd HF β]
  apply Finset.sum_congr rfl
  intro a _
  exact (IntrinsicULift.liftSurface_area_univ
    (FiniteCut.MarkedCut.pieceAt l.group κ hi hs hd HF β a).model.surface).symm

end WP.V5.Stage1.OriginalMarkedCut
