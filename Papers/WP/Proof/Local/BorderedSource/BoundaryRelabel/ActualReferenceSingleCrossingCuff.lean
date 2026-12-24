import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPartialCutCurveComponents
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSeparatingReferenceDescent
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualCrossedPrimitiveDisjointCuff

/-! The actual original quotient transports a simple single-crossing pair
and the disjoint cuff constructed in its higher Euler cut component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.CoreEndsDictionary
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.PrimitiveTransport

variable {R : CofiniteSurfaceGroup} (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Δ" => l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
local notation "π₀" => projection R.val
local notation "e" => WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l

/-- In a native retained cut whose component at the original crossing
has Euler characteristic at most −2, there is an actual disjoint-curve path. -/
theorem actual_reference_single_crossing_curve_path_of_higher_cut
    (A : Finset (Set (OrbitSurface R.val))) (F : Finset (Classes.Primitive Δ))
    (hF : e '' cutTrace Δ F = ⋃ T ∈ A, T)
    (hs : ∀ c ∈ F,
      InjOn (π ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (a b : ActualSimpleCurveApartFrom A) (hOne : actualCurveTraceIntersectionCount a.val b.val = 1)
    (hLarge : ∀ z : ℍ, ∀ hz : z ∈ cutOpen Δ F,
      π₀ z ∈ curveTrace a.val.val ∩ curveTrace b.val.val →
        2 ≤ (OriginalBD.borderedGeometry Δ F z hz (actual_reference_native_finite_area R l)
          hs hd).negativeEuler) :
    Relation.ReflTransGen (fun x y : ActualSimpleCurveApartFrom A =>
      ActualCurveTraceStep x.val y.val) a b := by
  classical
  have hNe : curveTrace a.val.val ≠ curveTrace b.val.val := by
    intro he
    simp [actualCurveTraceIntersectionCount,he] at hOne
  have hCard : (curveTrace a.val.val ∩ curveTrace b.val.val).ncard = 1 := by
    change Nat.card ↥(curveTrace a.val.val ∩ curveTrace b.val.val) = 1
    simpa only [actualCurveTraceIntersectionCount,hNe,ite_false] using hOne
  obtain ⟨p,hp⟩ := Set.ncard_eq_one.mp hCard
  have hpMem : p ∈ curveTrace a.val.val ∩ curveTrace b.val.val := hp.symm ▸ mem_singleton _
  obtain ⟨z,hzProj⟩ := projection_surjective R.val p
  have hzIn : π₀ z ∈ curveTrace a.val.val ∩ curveTrace b.val.val := hzProj.symm ▸ hpMem
  let U (c : ActualSimpleCurveApartFrom A) := axisToNative R.val l c.val.val
  let J (c : ActualSimpleCurveApartFrom A) := Classes.classOf Δ (U c)
  have hTrace (c : ActualSimpleCurveApartFrom A) :
      e '' Classes.trace Δ (J c) = curveTrace c.val.val := by
    rw [Classes.trace_classOf,image_image]
    rfl
  have hSimpleRaw (c : ActualSimpleCurveApartFrom A) :
      InjOn (π ∘ (U c).axis) (Ico 0 (U c).period) :=
    fun _ hx _ hy he => c.val.property hx hy (congrArg e he)
  have hSimple (c : ActualSimpleCurveApartFrom A) :
      InjOn (π ∘ (Classes.representative Δ (J c)).axis)
        (Ico 0 (Classes.length Δ (J c))) := by
    have hEq : conjugateOrInverse (U c).deck (Classes.representative Δ (J c)).deck := by
      apply (Classes.class_eq_iff Δ (U c) (Classes.representative Δ (J c))).mp
      exact (Classes.class_representative Δ (J c)).symm
    exact (rawAxis_injOn_iff_of_relation Δ (U c) _ hEq).mp (hSimpleRaw c)
  have hAvoid (c : ActualSimpleCurveApartFrom A) : Classes.trace Δ (J c) ⊆ (cutTrace Δ F)ᶜ := by
    intro x hx hxF
    have hxA : e x ∈ ⋃ T ∈ A, T := hF ▸ mem_image_of_mem e hxF
    obtain ⟨T,hT⟩ := mem_iUnion.mp hxA
    obtain ⟨hTA,hxT⟩ := mem_iUnion.mp hT
    exact Set.disjoint_left.mp (c.property T hTA) (hTrace c ▸ mem_image_of_mem e hx) hxT
  have haIn : π z ∈ Classes.trace Δ (J a) :=
    (e).injective.mem_set_image.mp ((hTrace a).symm ▸ hzIn.1)
  have hbIn : π z ∈ Classes.trace Δ (J b) :=
    (e).injective.mem_set_image.mp ((hTrace b).symm ▸ hzIn.2)
  have hz : z ∈ cutOpen Δ F := hAvoid a haIn
  have hClass : J a ≠ J b := by
    intro he
    apply hNe
    rw [← hTrace a,← hTrace b,he]
  have hOneNative : (Classes.trace Δ (J a) ∩ Classes.trace Δ (J b)).Subsingleton := by
    intro x hx y hy
    apply (e).injective
    have hx' : e x ∈ curveTrace a.val.val ∩ curveTrace b.val.val :=
      ⟨hTrace a ▸ mem_image_of_mem e hx.1,hTrace b ▸ mem_image_of_mem e hx.2⟩
    have hy' : e y ∈ curveTrace a.val.val ∩ curveTrace b.val.val :=
      ⟨hTrace a ▸ mem_image_of_mem e hy.1,hTrace b ▸ mem_image_of_mem e hy.2⟩
    rw [hp] at hx' hy'
    exact (mem_singleton_iff.mp hx').trans (mem_singleton_iff.mp hy').symm
  obtain ⟨c,_,hc,hca,hcb,hCF⟩ := exists_actual_disjoint_cuff_of_single_crossing_in_higher_cut Δ
    (actual_reference_native_finite_area R l) F hs hd z hz (hLarge z hz hzIn) (J a) (J b) hClass
    (hSimple a) (hSimple b) haIn hbIn hOneNative (hAvoid a) (hAvoid b)
  let C := originalSimpleCurveOfNativeCuff l c hc
  have hC : curveTrace C.val = e '' Classes.trace Δ c :=
    originalSimpleCurveOfNativeCuff_trace l c hc
  have hCA : ∀ T ∈ A, Disjoint (curveTrace C.val) T := by
    intro T hTA
    apply Set.disjoint_left.mpr
    intro x hx hxT
    obtain ⟨y,hy,rfl⟩ := hC ▸ hx
    have hyF : e y ∈ e '' cutTrace Δ F :=
      hF.symm ▸ mem_iUnion.mpr ⟨T,mem_iUnion.mpr ⟨hTA,hxT⟩⟩
    obtain ⟨d,hdF,hyD⟩ := (e).injective.mem_set_image.mp hyF
    exact Set.disjoint_left.mp (hCF d hdF) hy hyD
  let w : ActualSimpleCurveApartFrom A := ⟨C,hCA⟩
  let Rel (x y : ActualSimpleCurveApartFrom A) := ActualCurveTraceStep x.val y.val
  have hAw : Rel a w := Or.inr (by
    change Disjoint (curveTrace a.val.val) (curveTrace C.val)
    rw [← hTrace a,hC,disjoint_image_iff (e).injective]
    exact hca.symm)
  have hWb : Rel w b := Or.inr (by
    change Disjoint (curveTrace C.val) (curveTrace b.val.val)
    rw [hC,← hTrace b,disjoint_image_iff (e).injective]
    exact hcb)
  exact (Relation.ReflTransGen.single hAw).tail hWb

end WP.V5.BoundaryRelabelProposal
