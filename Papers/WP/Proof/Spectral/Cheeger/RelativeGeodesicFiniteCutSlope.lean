import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicWeakSlope
import Papers.WP.Proof.Geometry.ActualFiniteCutQuotientSurface
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ConstantWeakEnergy

/-! The slope-to-weak-gradient comparison uses the literal weak form on the
intrinsic closed quotient of a finite cut. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory WP.Analysis.MetricRelaxation
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- The metric slope of a real function on an actual bordered cut piece
has the energy density of its weak gradient almost everywhere in the
interior, provided the lifted function is C¹ there. -/
theorem finiteCut_localSlope_sq_eq_weakGradient
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (cuts : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ cuts, InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ cuts, ∀ d ∈ cuts, c ≠ d →
      Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (base : ℍ) (hbase : base ∈ cutOpen Δ cuts)
    (f : Space (pieceGroup Δ cuts base) (pieceDomain Δ cuts base) → ℝ)
    {gx gy : Plane → ℂ}
    (hsmooth : ContDiffOn ℝ 1 (domainPlaneLift (pieceGroup Δ cuts base)
      (pieceDomain Δ cuts base) (pieceDomain_interior_nonempty Δ cuts base hbase)
      (fun p => (f p : ℂ))) (planeInterior (pieceDomain Δ cuts base)))
    (hweak : WeakGradientOn (planeInterior (pieceDomain Δ cuts base))
      (domainPlaneLift (pieceGroup Δ cuts base)
        (pieceDomain Δ cuts base) (pieceDomain_interior_nonempty Δ cuts base hbase)
        (fun p => (f p : ℂ))) gx gy) :
    ∀ᵐ x : ℍ ∂volume, x ∈ interior (pieceDomain Δ cuts base) →
      localSlope f ((finiteCutQuotientSurface Δ hf cuts hs hd base hbase).project x) ^ 2 =
        ENNReal.ofReal (x.im ^ 2 * (‖gx (x.re, x.im)‖ ^ 2 + ‖gy (x.re, x.im)‖ ^ 2)) := by
  let Γ := pieceGroup Δ cuts base
  let C := pieceDomain Δ cuts base
  let hI : (interior C).Nonempty := pieceDomain_interior_nonempty Δ cuts base hbase
  let S := finiteCutQuotientSurface Δ hf cuts hs hd base hbase
  let G := domainPlaneLift Γ C hI (fun p => (f p : ℂ))
  let F (w : ℂ) := (G (Complex.equivRealProdCLM w)).re
  have hG (p : Plane) : ((G p).re : ℂ) = G p := by
    by_cases hp : 0 < p.2 <;> simp [G, domainPlaneLift, hp]
  have hF : ContDiffOn ℝ 1 F (Complex.equivRealProdCLM ⁻¹' planeInterior C) := by
    apply Complex.reCLM.contDiff.comp_contDiffOn
    exact hsmooth.comp Complex.equivRealProdCLM.contDiff.contDiffOn (fun _ hp => hp)
  have hweak' : WeakGradientOn (planeInterior C)
      (fun p : Plane => (F (Complex.equivRealProdCLM.symm p) : ℂ)) gx gy := by
    have hFG : (fun p : Plane => (F (Complex.equivRealProdCLM.symm p) : ℂ)) = G := by
      funext p
      simpa [F] using hG p
    rwa [hFG]
  have hmem (x : ℍ) : (x.re, x.im) ∈ planeInterior C ↔ x ∈ interior C := by
    constructor
    · rintro ⟨_, hx⟩
      exact hx
    · exact fun hx => ⟨x.im_pos, hx⟩
  have hchart (x : ℍ) (_hx : (x.re, x.im) ∈ planeInterior C) :
      F (x : ℂ) = f (S.project x) := by
    change (G (x.re, x.im)).re =
      f (projection Γ C (basePoint C hI) x)
    have heq : (⟨⟨x.re, x.im⟩, x.im_pos⟩ : ℍ) = x :=
      UpperHalfPlane.ext_re_im rfl rfl
    simp [G, domainPlaneLift, x.im_pos, heq]
  have he := quotient_interior_localSlope_sq_eq_weakGradient S f F
    (planeInterior_isOpen C) hF (fun x hx => (hmem x).mp hx) hchart hweak'
  filter_upwards [he] with x hx hxi
  exact hx ((hmem x).mpr hxi)

end WP.Spectral.RelativeGeodesic
