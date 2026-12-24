import Papers.WP.Proof.Local.MarkedQuotientMassTransport.Unframed
import Papers.WP.Proof.Local.QuotientMassTransport.Transport

/-! The mass-transport step in (X.4) on the original hyperbolic quotient.
A root-null Borel equivariant exceptional set has zero physical area on
almost every whole surface. No uniform area or compactness is required. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Metric Topology TopologicalSpace
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

namespace WP.V5.Local.ConformalWitness.BadCapAnchor

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.TupleIntegral
open WP.V5.Local.QuotientMassTransport WP.V5.Local.MarkedQuotientMTP

/-- In the actual Chabauty topology the condition of being at original
quotient distance strictly less than `R` is open jointly in group and lift. -/
theorem isOpen_root_quotient_distance_lt (R : ℝ) :
    IsOpen {p : SurfaceGroup×ℍ | quotientDistance p.1 (root p.1) (projection p.1 p.2)<R} := by
  let U : Set (PSL2×ℍ) := {p | dist UpperHalfPlane.I (p.1 • p.2)<R}
  have hDist : Continuous (fun p : PSL2×ℍ => dist UpperHalfPlane.I (p.1 • p.2)) :=
    continuous_const.dist (continuous_smul : Continuous (fun p : PSL2×ℍ=>p.1 • p.2))
  have hU : IsOpen U := isOpen_lt hDist continuous_const
  have he (Γ : SurfaceGroup) (z : ℍ) :
      quotientDistance Γ (root Γ) (projection Γ z)<R ↔ ∃ a∈Γ.val.group,(a,z)∈U := by
    change infDist UpperHalfPlane.I (MulAction.orbit (Deck Γ) z)<R ↔ _
    rw [infDist_lt_iff ⟨z,MulAction.mem_orbit_self z⟩]
    constructor
    · rintro ⟨_,⟨a,rfl⟩,ha⟩
      exact ⟨a.val,a.property,ha⟩
    · rintro ⟨a,ha,h⟩
      exact ⟨a • z,MulAction.mem_orbit_iff.mpr ⟨(⟨a,ha⟩:Deck Γ),rfl⟩,h⟩
  apply isOpen_prod_iff.mpr
  intro Γ z hΓz
  obtain ⟨a,ha,haz⟩ := (he Γ z).mp hΓz
  obtain ⟨V,W,hV,hW,haV,hzW,hVW⟩ := isOpen_prod_iff.mp hU a z haz
  let Q : Set SurfaceGroup := Subtype.val ⁻¹' hit V
  have hVg : IsOpen (hit V) := by
    change IsOpen[TopologicalSpace.generateFrom chabautySubbasis] (hit V)
    exact isOpen_generateFrom_of_mem (Or.inl ⟨V,hV,rfl⟩)
  refine ⟨Q,W,hVg.preimage continuous_subtype_val,hW,⟨a,ha,haV⟩,hzW,?_⟩
  rintro ⟨Λ,w⟩ ⟨⟨b,hb,hbV⟩,hwW⟩
  exact (he Λ w).mpr ⟨b,hb,hVW ⟨hbV,hwW⟩⟩

/-- Passage from a root-null invariant event to a null physical-area set on
almost every actual surface, via the bounded-radius transport of (X.4).
The Borel and equivariance premises refer to the same quotient subset. -/
theorem actual_irs_equivariant_set_area_zero_of_root_null
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) (hη : IsSurfaceIRS η)
    (Z : ∀ Γ : SurfaceGroup,Set (OrbitSurface Γ))
    (hZ : ∀ Γ Δ : SurfaceGroup,
      let := metricSpaceFromSpecification Γ (C.geometry Γ)
      let := metricSpaceFromSpecification Δ (C.geometry Δ)
      ∀ e : OrbitSurface Γ ≃ᵢ OrbitSurface Δ,MeasurePreserving e (area Γ) (area Δ) →
        ∀ q : OrbitSurface Γ,e q∈Z Δ ↔ q∈Z Γ)
    (hB : MeasurableSet {p : SurfaceGroup×ℍ | projection p.1 p.2 ∈ Z p.1})
    (hRoot : ∀ᵐ Γ ∂η,root Γ∉Z Γ) :
    ∀ᵐ Γ ∂η,area Γ (Z Γ)=0 := by
  classical
  let A (n : ℕ) (Γ : SurfaceGroup) (p : OrbitSurface Γ) :=
    {q | quotientDistance Γ p q<(n:ℝ) ∧ q∈Z Γ}
  let m (n : ℕ) (Γ : SurfaceGroup) (p q : OrbitSurface Γ) :=
    (A n Γ p).indicator (fun _=>(1:ℝ≥0∞)) q
  have hm (n : ℕ) : IsometryInvariantPairTest C (m n) := by
    intro Γ Δ
    dsimp only
    let := metricSpaceFromSpecification Γ (C.geometry Γ)
    let := metricSpaceFromSpecification Δ (C.geometry Δ)
    intro e hE p q
    have hdist := e.isometry.dist_eq p q
    rw [installed_dist_eq Δ (C.geometry Δ),installed_dist_eq Γ (C.geometry Γ)] at hdist
    simp only [m,indicator,mem_ofPred_eq,A,hdist,hZ Γ Δ e hE q]
  let B (n : ℕ) : Set (SurfaceGroup×ℍ) :=
    {p | quotientDistance p.1 (root p.1) (projection p.1 p.2)<(n:ℝ)} ∩
    {p | projection p.1 p.2∈Z p.1}
  have hBM (n : ℕ) : MeasurableSet (B n) := (isOpen_root_quotient_distance_lt n).measurableSet.inter hB
  have hMeas (n : ℕ) : Measurable (fun p : SurfaceGroup×ℍ=> m n p.1 (root p.1) (projection p.1 p.2)) := by
    have heq : (fun p : SurfaceGroup×ℍ=>m n p.1 (root p.1) (projection p.1 p.2)) =
        (B n).indicator (fun _=>(1:ℝ≥0∞)) := by
      funext p
      rfl
    rw [heq]
    exact measurable_const.indicator (hBM n)
  have hZero (n : ℕ) : ∀ᵐ Γ ∂η,area Γ (A n Γ (root Γ))=0 := by
    have h := actual_quotient_mass_transport C η hη.1 (surfaceIRS_reframe_invariant η hη)
      (m n) (hm n) (hMeas n)
    have hRight : (∫⁻ Γ, ∫⁻ q,m n Γ q (root Γ) ∂area Γ ∂η)=0 := by
      apply (lintegral_eq_zero_iff (measurable_actual_right_integral C (m n) (hm n) (hMeas n))).mpr
      filter_upwards [hRoot] with Γ hΓ
      have he (q : OrbitSurface Γ) : m n Γ q (root Γ)=0 := by
        apply indicator_of_notMem
        intro hA
        exact hΓ hA.2
      exact (lintegral_congr he).trans lintegral_zero
    have hLeft := (lintegral_eq_zero_iff (measurable_actual_left_integral C (m n) (hMeas n))).mp
      (h.trans hRight)
    filter_upwards [hLeft] with Γ hΓ
    have hProd : Measurable (Prod.mk Γ : ℍ→SurfaceGroup×ℍ) := measurable_prodMk_left
    have hBP : MeasurableSet (Prod.mk Γ ⁻¹' B n) := (hBM n).preimage hProd
    have hBQ : Measurable (fun z : ℍ=>m n Γ (root Γ) (projection Γ z)) := by
      have heq : (fun z : ℍ=>m n Γ (root Γ) (projection Γ z)) =
          (Prod.mk Γ ⁻¹' B n).indicator (fun _=>(1:ℝ≥0∞)) := by
        funext z
        rfl
      rw [heq]
      exact measurable_const.indicator hBP
    have hQ : Measurable (m n Γ (root Γ)) := measurable_quotient_of_pullback C Γ _ hBQ
    have hPre : (m n Γ (root Γ)) ⁻¹' {1} = A n Γ (root Γ) := by
      ext q
      change (m n Γ (root Γ) q=1) ↔ q∈A n Γ (root Γ)
      by_cases hq : q∈A n Γ (root Γ) <;> simp [m,hq]
    have hSet : MeasurableSet (A n Γ (root Γ)) :=
      hPre ▸ (measurableSet_singleton (1:ℝ≥0∞)).preimage hQ
    change (∫⁻ q,(A n Γ (root Γ)).indicator (1 : OrbitSurface Γ→ℝ≥0∞) q ∂area Γ)=0 at hΓ
    exact (lintegral_indicator_one (μ:=area Γ) hSet).symm.trans hΓ
  filter_upwards [ae_all_iff.mpr hZero] with Γ hΓ
  have hCover : Z Γ=⋃ n,A n Γ (root Γ) := by
    ext q
    constructor
    · intro hq
      obtain ⟨n,hn⟩ := exists_nat_gt (quotientDistance Γ (root Γ) q)
      exact mem_iUnion.mpr ⟨n,hn,hq⟩
    · intro hq
      obtain ⟨n,hn⟩ := mem_iUnion.mp hq
      exact hn.2
  rw [hCover]
  exact measure_iUnion_null hΓ

end WP.V5.Local.ConformalWitness.BadCapAnchor
