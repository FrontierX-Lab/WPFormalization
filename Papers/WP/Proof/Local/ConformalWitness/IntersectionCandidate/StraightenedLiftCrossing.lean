import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Lines
import Papers.WP.Proof.Geometry.HyperbolicDisjointAxisClasses
import Papers.WP.Proof.Geometry.AxisMatrixIntersection
import Papers.WP.Proof.Geometry.NoAsymptoticAxes
import Papers.WP.Proof.Geometry.CompactConvexTrueFaces
import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.C0Crossing
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.LiftedCrossingParity
import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.OrdinaryTargets

noncomputable section StraightGeodesicIntersectionCount

/-! Counting intersections of the original primitive geodesics by their
actual lifted endpoints and the two original simple loop traces. -/

set_option autoImplicit false

open Set WP.External.ShortLoopStraighteningGeometry
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification Axial.PrimitiveRoots
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicCollar

theorem alternating_axis_meeting_unique (A : SL(2, ℝ))
    (hA : (axisCurve A 0).im * (axisCurve A 1).im < 0)
    {s t u v : ℝ} (h : axis s = A • axis t) (h' : axis u = A • axis v) :
    axis s = axis u := by
  let a := A 0 0 * A 1 0
  let b := A 0 1 * A 1 1
  have ha : a ≠ 0 := by
    intro ha
    have hz : (axisCurve A 1).im = 0 := by rw [axisCurve_one_im, ← show a = A 0 0 * A 1 0 from rfl, ha]; simp
    rw [hz, mul_zero] at hA
    exact (lt_irrefl _ hA)
  have hZero {x y : ℝ} (he : axis x = A • axis y) : a * Real.exp y ^ 2 + b = 0 := by
    have hz := congrArg UpperHalfPlane.re he.symm
    change (A • axis y).re = 0 at hz
    rw [smul_axis_re] at hz
    rcases div_eq_zero_iff.mp hz with hn | hd
    · exact hn
    · have hi := (A • axis y).im_pos
      rw [smul_axis_im, hd, div_zero] at hi
      exact False.elim (lt_irrefl _ hi)
  have hh := hZero h
  have hh' := hZero h'
  have he : Real.exp t ^ 2 = Real.exp v ^ 2 := by
    apply mul_left_cancel₀ ha
    linarith
  have he' : Real.exp t = Real.exp v := by
    have ht := Real.exp_pos t
    have hv := Real.exp_pos v
    nlinarith [sq_nonneg (Real.exp t - Real.exp v)]
  rw [h, h', Real.exp_injective he']

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

def endpointFrame (γ δ b : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|) : SL(2, ℝ) :=
  (conjugator γ hγ)⁻¹ * b * conjugator δ hδ

theorem axis_meeting_of_normalized {γ δ b : Γ}
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    {s t : ℝ} (h : axis s = endpointFrame Γ γ δ b hγ hδ • axis t) :
    hyperbolicAxis γ hγ s = (b : SL(2, ℝ)) • hyperbolicAxis δ hδ t := by
  have h' := congrArg (fun z : ℍ => conjugator γ hγ • z) h
  simpa only [hyperbolicAxis, conjugateAxis, endpointFrame, mul_smul, smul_inv_smul] using h'

theorem axis_meeting_normalized {γ δ b : Γ}
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    {s t : ℝ} (h : hyperbolicAxis γ hγ s = (b : SL(2, ℝ)) • hyperbolicAxis δ hδ t) :
    axis s = endpointFrame Γ γ δ b hγ hδ • axis t := by
  have h' := congrArg (fun z : ℍ => (conjugator γ hγ)⁻¹ • z) h
  simpa only [hyperbolicAxis, conjugateAxis, endpointFrame, mul_smul, inv_smul_smul] using h'

private theorem axis_meeting_alternates {γ δ b : Γ}
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hpγ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ γ)
    (hpδ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ δ)
    (hDistinct : ¬∃ c : Γ, δ = c * γ * c⁻¹ ∨ δ = c * γ⁻¹ * c⁻¹)
    {s t : ℝ} (h : hyperbolicAxis γ hγ s = (b : SL(2, ℝ)) • hyperbolicAxis δ hδ t) :
    (axisCurve (endpointFrame Γ γ δ b hγ hδ) 0).im *
      (axisCurve (endpointFrame Γ γ δ b hγ hδ) 1).im < 0 := by
  let Q := endpointFrame Γ γ δ b hγ hδ
  have h' := axis_meeting_normalized Γ hγ hδ h
  obtain ⟨r, hr, hrt⟩ := exists_verticalParameter t
  have hz : (axisCurve Q r).im = 0 := by
    rw [axisCurve_eq_cayley Q r hr, hrt, ← h']
    exact cayley_axis_im_zero s
  rcases alternate_or_diameter_of_axisCurve_im_zero Q r hr hz with ha | hc
  · exact ha
  · exact False.elim (hDistinct (conjugateOrInverse_of_coincident_axes Γ γ δ hγ hδ hpγ hpδ b hc))

private theorem old_lifts_meet_of_alternating {γ δ b : Γ}
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F H : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hEndF : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hEndH : H 1 = (δ : SL(2, ℝ)) • H 0)
    (ha : (axisCurve (endpointFrame Γ γ δ b hγ hδ) 0).im *
      (axisCurve (endpointFrame Γ γ δ b hγ hδ) 1).im < 0) :
    ∃ s t : ℝ, wholeLift Γ F γ hEndF s = (b : SL(2, ℝ)) • wholeLift Γ H δ hEndH t := by
  let G := wholeLift Γ F γ hEndF
  let K := wholeLift Γ H δ hEndH
  let Q := endpointFrame Γ γ δ b hγ hδ
  obtain ⟨s, t, hst⟩ := periodic_curves_cross γ δ hγ hδ G K
    (wholeLift_add_one Γ F γ hEndF) (wholeLift_add_one Γ H δ hEndH)
    (wholeLift_injective Γ f hf F hF γ hEndF hγ) Q ha
  refine ⟨s, t, ?_⟩
  have he := congrArg (fun z : ℍ => conjugator γ hγ • z) hst
  simpa only [normalizedCurve, endpointFrame, Q, mul_smul, smul_inv_smul] using he

omit [DiscreteTopology Γ] in
private theorem crossing_deck_class_of_equal_projection
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (F H : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hH : ∀ t, OrbitSurface.projection Γ (H t) = g.map t)
    {γ δ : Γ} (hEndF : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hEndH : H 1 = (δ : SL(2, ℝ)) • H 0)
    {b c : Γ} {s t u v : ℝ}
    (hb : wholeLift Γ F γ hEndF s = (b : SL(2, ℝ)) • wholeLift Γ H δ hEndH t)
    (hc : wholeLift Γ F γ hEndF u = (c : SL(2, ℝ)) • wholeLift Γ H δ hEndH v)
    (hEqual : OrbitSurface.projection Γ (wholeLift Γ F γ hEndF s) =
      OrbitSurface.projection Γ (wholeLift Γ F γ hEndF u)) :
    ∃ m n : ℤ, c = γ ^ m * b * (δ ^ n)⁻¹ ∧
      wholeLift Γ F γ hEndF u = ((γ ^ m : Γ) : SL(2, ℝ)) • wholeLift Γ F γ hEndF s ∧
      wholeLift Γ H δ hEndH v = ((δ ^ n : Γ) : SL(2, ℝ)) • wholeLift Γ H δ hEndH t := by
  let G := wholeLift Γ F γ hEndF
  let K := wholeLift Γ H δ hEndH
  let π := OrbitSurface.projection Γ
  have hProj {d : Γ} {a a' : ℝ} (h : G a = (d : SL(2, ℝ)) • K a') :
      π (G a) = π (K a') :=
    (congrArg π h).trans (OrbitSurface.projection_smul Γ d _)
  obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff Γ (G s) (G u)).mp hEqual
  obtain ⟨e,he⟩ := (OrbitSurface.projection_eq_iff Γ (K t) (K v)).mp
    ((hProj hb).symm.trans (hEqual.trans (hProj hc)))
  obtain ⟨m, hm⟩ := wholeLift_intersection_deck_power Γ f hf F hF γ hEndF d u s hd.symm
  obtain ⟨n, hn⟩ := wholeLift_intersection_deck_power Γ g hg H hH δ hEndH e v t he.symm
  have hde : c * e = d * b := by
    apply IsCancelSMul.right_cancel _ _ (K t)
    rw [mul_smul, mul_smul, he]
    change (c : SL(2, ℝ)) • K v = (d : SL(2, ℝ)) • ((b : SL(2, ℝ)) • K t)
    rw [← hc, ← hb]
    exact hd.symm
  refine ⟨m, n, ?_, hm ▸ hd.symm, hn ▸ he.symm⟩
  rw [← hm, ← hn, ← hde]
  group

private theorem old_crossing_deck_class
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (p : OrbitSurface Γ) (hint : f.trace ∩ g.trace = {p})
    (F H : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hH : ∀ t, OrbitSurface.projection Γ (H t) = g.map t)
    {γ δ : Γ} (hEndF : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hEndH : H 1 = (δ : SL(2, ℝ)) • H 0)
    {b c : Γ} {s t u v : ℝ}
    (hb : wholeLift Γ F γ hEndF s = (b : SL(2, ℝ)) • wholeLift Γ H δ hEndH t)
    (hc : wholeLift Γ F γ hEndF u = (c : SL(2, ℝ)) • wholeLift Γ H δ hEndH v) :
    ∃ m n : ℤ, c = γ ^ m * b * (δ ^ n)⁻¹ ∧
      wholeLift Γ F γ hEndF u = ((γ ^ m : Γ) : SL(2, ℝ)) • wholeLift Γ F γ hEndF s ∧
      wholeLift Γ H δ hEndH v = ((δ ^ n : Γ) : SL(2, ℝ)) • wholeLift Γ H δ hEndH t := by
  let G := wholeLift Γ F γ hEndF
  let K := wholeLift Γ H δ hEndH
  let π := OrbitSurface.projection Γ
  have hProj {d : Γ} {a a' : ℝ} (h : G a = (d : SL(2, ℝ)) • K a') :
      π (G a) = π (K a') :=
    (congrArg π h).trans (OrbitSurface.projection_smul Γ d _)
  have hPoint {d : Γ} {a a' : ℝ} (h : G a = (d : SL(2, ℝ)) • K a') :
      π (G a) = p := by
    apply mem_singleton_iff.mp
    rw [← hint]
    refine ⟨?_, ?_⟩
    · rw [← wholeLift_projected_trace Γ f F hF γ hEndF]
      exact ⟨a, rfl⟩
    · rw [hProj h, ← wholeLift_projected_trace Γ g H hH δ hEndH]
      exact ⟨a', rfl⟩
  exact crossing_deck_class_of_equal_projection Γ f g hf hg F H hF hH hEndF hEndH hb hc
    ((hPoint hb).trans (hPoint hc).symm)

/-- For two distinct original unoriented primitive classes, straightening
two simple representatives meeting in one point gives at most one
intersection in the actual quotient. -/
theorem straightProjectedAxes_inter_subsingleton
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (p : OrbitSurface Γ) (hint : f.trace ∩ g.trace = {p})
    (F H : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hH : ∀ t, OrbitSurface.projection Γ (H t) = g.map t)
    (γ δ : Γ) (hEndF : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hEndH : H 1 = (δ : SL(2, ℝ)) • H 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hpγ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ γ)
    (hpδ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ δ)
    (hDistinct : ¬∃ c : Γ, δ = c * γ * c⁻¹ ∨ δ = c * γ⁻¹ * c⁻¹) :
    ((OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) ∩
      (OrbitSurface.projection Γ '' range (hyperbolicAxis δ hδ))).Subsingleton := by
  let π := OrbitSurface.projection Γ
  intro x hx y hy
  obtain ⟨⟨_, ⟨s, rfl⟩, rfl⟩, _, ⟨t, rfl⟩, ht⟩ := hx
  obtain ⟨⟨_, ⟨u, rfl⟩, rfl⟩, _, ⟨v, rfl⟩, hv⟩ := hy
  obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp ht
  obtain ⟨c, hc⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hv
  let Q := endpointFrame Γ γ δ c hγ hδ
  have hbAlt := axis_meeting_alternates Γ hγ hδ hpγ hpδ hDistinct hb.symm
  have hcAlt := axis_meeting_alternates Γ hγ hδ hpγ hpδ hDistinct hc.symm
  obtain ⟨s', t', hb'⟩ := old_lifts_meet_of_alternating Γ hγ hδ f hf F H hF hEndF hEndH hbAlt
  obtain ⟨u', v', hc'⟩ := old_lifts_meet_of_alternating Γ hγ hδ f hf F H hF hEndF hEndH hcAlt
  obtain ⟨m, n, hbc, _, _⟩ := old_crossing_deck_class Γ f g hf hg p hint F H hF hH hEndF hEndH hb' hc'
  let L := translationLength (γ : SL(2, ℝ))
  let M := translationLength (δ : SL(2, ℝ))
  have hShift : hyperbolicAxis γ hγ (s + m * L) =
      (c : SL(2, ℝ)) • hyperbolicAxis δ hδ (t + n * M) := by
    rw [← zpow_smul_axis γ _ L (hyperbolicAxis_translates γ hγ),
      ← zpow_smul_axis δ _ M (hyperbolicAxis_translates δ hδ), ← hb, hbc]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, mul_smul, inv_smul_smul] <;> rfl
  have hsame := alternating_axis_meeting_unique Q hcAlt
    (axis_meeting_normalized Γ hγ hδ hShift) (axis_meeting_normalized Γ hγ hδ hc.symm)
  have hAxis : hyperbolicAxis γ hγ (s + m * L) = hyperbolicAxis γ hγ u := by
    exact congrArg (fun z : ℍ => conjugator γ hγ • z) hsame
  change π (hyperbolicAxis γ hγ s) = π (hyperbolicAxis γ hγ u)
  rw [← hAxis, ← zpow_smul_axis γ _ L (hyperbolicAxis_translates γ hγ)]
  exact (OrbitSurface.projection_smul Γ (γ ^ m) _).symm

/-- Straightening two distinct actual primitive classes does not increase
their number of crossings. Every geodesic crossing maps to one original
crossing through its lifted pair of alternating ideal endpoints. -/
theorem straightProjectedAxes_inter_embedding
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (F H : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hH : ∀ t, OrbitSurface.projection Γ (H t) = g.map t)
    (γ δ : Γ) (hEndF : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hEndH : H 1 = (δ : SL(2, ℝ)) • H 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hpγ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ γ)
    (hpδ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ δ)
    (hDistinct : ¬∃ c : Γ, δ = c * γ * c⁻¹ ∨ δ = c * γ⁻¹ * c⁻¹) :
    Nonempty (↥((OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) ∩
      (OrbitSurface.projection Γ '' range (hyperbolicAxis δ hδ))) ↪ ↥(f.trace ∩ g.trace)) := by
  classical
  let π := OrbitSurface.projection Γ
  let G := wholeLift Γ F γ hEndF
  let K := wholeLift Γ H δ hEndH
  let S := (π '' range (hyperbolicAxis γ hγ)) ∩ (π '' range (hyperbolicAxis δ hδ))
  let W (x : S) (y : ↥(f.trace ∩ g.trace)) : Prop :=
    ∃ (b : Γ) (s t u v : ℝ),
      hyperbolicAxis γ hγ s = (b : SL(2,ℝ)) • hyperbolicAxis δ hδ t ∧
      π (hyperbolicAxis γ hγ s) = x.val ∧
      G u = (b : SL(2,ℝ)) • K v ∧ π (G u) = y.val
  have hExists (x : S) : ∃ y, W x y := by
    obtain ⟨⟨_,⟨s,rfl⟩,hs⟩,_,⟨t,rfl⟩,ht⟩ := x.property
    obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp (ht.trans hs.symm)
    have hbAlt := axis_meeting_alternates Γ hγ hδ hpγ hpδ hDistinct hb.symm
    obtain ⟨u,v,huv⟩ := old_lifts_meet_of_alternating Γ hγ hδ f hf F H hF hEndF hEndH hbAlt
    have hG : π (G u) ∈ f.trace := by
      rw [← wholeLift_projected_trace Γ f F hF γ hEndF]
      exact mem_range_self u
    have hK : π (K v) ∈ g.trace := by
      rw [← wholeLift_projected_trace Γ g H hH δ hEndH]
      exact mem_range_self v
    have hProj : π (G u) = π (K v) :=
      (congrArg π huv).trans (OrbitSurface.projection_smul Γ b _)
    exact ⟨⟨π (G u),hG,hProj.symm ▸ hK⟩,b,s,t,u,v,hb.symm,hs,huv,rfl⟩
  choose e he using hExists
  refine ⟨⟨e,?_⟩⟩
  intro x y hx
  obtain ⟨b,s,t,s',t',hb,hx₀,hb',hx₁⟩ := he x
  obtain ⟨c,u,v,u',v',hc,hy₀,hc',hy₁⟩ := he y
  have heq : π (G s') = π (G u') := hx₁.trans ((congrArg Subtype.val hx).trans hy₁.symm)
  obtain ⟨m,n,hbc,_,_⟩ := crossing_deck_class_of_equal_projection Γ f g hf hg F H hF hH
    hEndF hEndH hb' hc' heq
  let L := translationLength (γ : SL(2,ℝ))
  let M := translationLength (δ : SL(2,ℝ))
  have hShift : hyperbolicAxis γ hγ (s + m * L) =
      (c : SL(2,ℝ)) • hyperbolicAxis δ hδ (t + n * M) := by
    rw [← zpow_smul_axis γ _ L (hyperbolicAxis_translates γ hγ),
      ← zpow_smul_axis δ _ M (hyperbolicAxis_translates δ hδ),hb,hbc]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_zpow,mul_smul,inv_smul_smul]
  have hcAlt := axis_meeting_alternates Γ hγ hδ hpγ hpδ hDistinct hc
  have hSame := alternating_axis_meeting_unique (endpointFrame Γ γ δ c hγ hδ) hcAlt
    (axis_meeting_normalized Γ hγ hδ hShift) (axis_meeting_normalized Γ hγ hδ hc)
  have hAxis := congrArg (fun z : ℍ => conjugator γ hγ • z) hSame
  have hProj : π (hyperbolicAxis γ hγ s) = π (hyperbolicAxis γ hγ u) := by
    change hyperbolicAxis γ hγ (s + m * L) = hyperbolicAxis γ hγ u at hAxis
    rw [← hAxis,← zpow_smul_axis γ _ L (hyperbolicAxis_translates γ hγ)]
    exact (OrbitSurface.projection_smul Γ (γ^m) _).symm
  exact Subtype.ext (hx₀.symm.trans (hProj.trans hy₀))

#print axioms straightProjectedAxes_inter_embedding

/-- Sharing a nonzero power identifies the two original primitive
generators up to inversion. -/
theorem eq_or_inv_of_equal_integer_power (γ δ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hpγ : ∀ e : Γ, ∀ k : ℕ, 2 ≤ k → e ^ k ≠ γ)
    (hpδ : ∀ e : Γ, ∀ k : ℕ, 2 ≤ k → e ^ k ≠ δ)
    (m n : ℤ) (hm : m ≠ 0) (h : γ ^ m = δ ^ n) : δ = γ ∨ δ = γ⁻¹ := by
  have hc : Commute δ (γ ^ m) := by
    rw [h]
    exact (Commute.refl δ).zpow_right n
  have hδ : ∃ k : ℤ, δ = γ ^ k := by
    cases m with
    | ofNat k =>
      have hk : 0 < k := by
        by_contra h
        have : k = 0 := by omega
        exact hm (by simp [this])
      change Commute δ (γ ^ (k : ℤ)) at hc
      exact (commute_iff_zpow_of_primitive_root Γ (γ ^ k) γ hγ hpγ k hk rfl δ).mp
        (by simpa only [zpow_natCast] using hc)
    | negSucc k =>
      have hn : Commute δ ((γ ^ (k + 1))⁻¹) := by simpa only [zpow_negSucc] using hc
      exact (commute_iff_zpow_of_primitive_root Γ (γ ^ (k + 1)) γ hγ hpγ (k + 1)
        (Nat.succ_pos _) rfl δ).mp (by simpa only [inv_inv] using hn.inv_right)
  obtain ⟨k, hk⟩ := hδ
  exact eq_or_inv_of_primitive_zpow γ δ hpδ k hk

/-- When the chosen translated lift meets the first old lift twice, their
original primitive cyclic actions agree up to orientation. -/
theorem old_crossings_conjugate_endpoints
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (p : OrbitSurface Γ) (hint : f.trace ∩ g.trace = {p})
    (F H : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hH : ∀ t, OrbitSurface.projection Γ (H t) = g.map t)
    (γ δ : Γ) (hEndF : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hEndH : H 1 = (δ : SL(2, ℝ)) • H 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hpγ : ∀ e : Γ, ∀ k : ℕ, 2 ≤ k → e ^ k ≠ γ)
    (hpδ : ∀ e : Γ, ∀ k : ℕ, 2 ≤ k → e ^ k ≠ δ)
    (b : Γ) {s t u v : ℝ}
    (h₁ : wholeLift Γ F γ hEndF s = (b : SL(2, ℝ)) • wholeLift Γ H δ hEndH t)
    (h₂ : wholeLift Γ F γ hEndF u = (b : SL(2, ℝ)) • wholeLift Γ H δ hEndH v)
    (hn : wholeLift Γ F γ hEndF u ≠ wholeLift Γ F γ hEndF s) :
    b * δ * b⁻¹ = γ ∨ b * δ * b⁻¹ = γ⁻¹ := by
  obtain ⟨m, n, h, hmPoint, _⟩ :=
    old_crossing_deck_class Γ f g hf hg p hint F H hF hH hEndF hEndH h₁ h₂
  have hm : m ≠ 0 := by
    rintro rfl
    exact hn (by simpa only [zpow_zero, Subgroup.coe_one, one_smul] using hmPoint)
  let η := b * δ * b⁻¹
  have hpη : ∀ e : Γ, ∀ k : ℕ, 2 ≤ k → e ^ k ≠ η := by
    intro e k hk he
    apply hpδ (b⁻¹ * e * b) k hk
    calc
      _ = b⁻¹ * e ^ k * b := by
        simpa only [inv_inv] using (conj_pow (i := k) (a := b⁻¹) (b := e))
      _ = δ := by rw [he]; dsimp [η]; group
  have hPow : γ ^ m = η ^ n := by
    rw [show η ^ n = b * δ ^ n * b⁻¹ from conj_zpow]
    calc
      γ ^ m = (γ ^ m * b * (δ ^ n)⁻¹) * δ ^ n * b⁻¹ := by group
      _ = _ := by rw [← h]
  exact eq_or_inv_of_equal_integer_power Γ γ η hγ hpγ hpη m n hm hPow

/-- In the actual discrete group, a shared ideal endpoint already
identifies the aligned primitive cyclic group, including either orientation. -/
theorem aligned_primitive_of_shared_ideal_endpoint (γ δ b : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hpγ : ∀ e : Γ, ∀ k : ℕ, 2 ≤ k → e ^ k ≠ γ)
    (hpδ : ∀ e : Γ, ∀ k : ℕ, 2 ≤ k → e ^ k ≠ δ)
    (hz : (axisCurve (endpointFrame Γ γ δ b hγ hδ) 0).im = 0 ∨
      (axisCurve (endpointFrame Γ γ δ b hγ hδ) 1).im = 0) :
    b * δ * b⁻¹ = γ ∨ b * δ * b⁻¹ = γ⁻¹ := by
  let P := conjugator γ hγ
  let R := conjugator δ hδ
  let Q := endpointFrame Γ γ δ b hγ hδ
  let η : Γ := b * δ * b⁻¹
  let D := conjugatedGroup Γ P
  letI : DiscreteTopology D := conjugatedGroup_discrete Γ P
  let A := P⁻¹ * (γ : SL(2, ℝ)) * P
  let B := Q * diagonal (traceLength δ) * Q⁻¹
  let E := P⁻¹ * (η : SL(2, ℝ)) * P
  have hAm : diagonal (traceLength γ) ∈ D ∨ -diagonal (traceLength γ) ∈ D := by
    change P * diagonal (traceLength γ) * P⁻¹ ∈ Γ ∨
      P * (-diagonal (traceLength γ)) * P⁻¹ ∈ Γ
    rcases conjugator_spec γ hγ with h | h
    · exact Or.inl (h ▸ γ.property)
    · exact Or.inr (by simpa only [mul_neg, neg_mul] using (h ▸ γ.property))
  have hE : E = B ∨ E = -B := by
    change P⁻¹ * ((b : SL(2, ℝ)) * δ * (b : SL(2, ℝ))⁻¹) * P = B ∨ _
    have heq : P⁻¹ * ((b : SL(2, ℝ)) * (R * diagonal (traceLength δ) * R⁻¹) *
        (b : SL(2, ℝ))⁻¹) * P = B := by
      dsimp [B, Q, endpointFrame, P, R]
      group
    rcases conjugator_spec δ hδ with h | h
    · exact Or.inl (h.symm ▸ heq)
    · right
      change P⁻¹ * ((b : SL(2, ℝ)) * (δ : SL(2, ℝ)) * (b : SL(2, ℝ))⁻¹) * P = -B
      calc
        _ = P⁻¹ * ((b : SL(2, ℝ)) * -(R * diagonal (traceLength δ) * R⁻¹) *
            (b : SL(2, ℝ))⁻¹) * P :=
          congrArg (fun d : SL(2, ℝ) => P⁻¹ * ((b : SL(2, ℝ)) * d * (b : SL(2, ℝ))⁻¹) * P) h
        _ = -B := by simpa only [mul_neg, neg_mul] using congrArg Neg.neg heq
  have hEm : E ∈ D := by
    change P * E * P⁻¹ ∈ Γ
    simpa only [E, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_right, mul_inv_cancel, mul_one] using η.property
  have hBm : B ∈ D ∨ -B ∈ D := by
    rcases hE with he | he
    · exact Or.inl (he ▸ hEm)
    · exact Or.inr (he ▸ hEm)
  have hProducts : (Q 0 0 * Q 1 0) * (Q 0 1 * Q 1 1) = 0 := by
    rcases hz with h0 | h1
    · have hd : Q 0 1 ^ 2 + Q 1 1 ^ 2 ≠ 0 := by
        simpa only [axisDenominator, Complex.normSq_apply, pow_two,
          show ((0 : unitInterval) : ℝ) = 0 from rfl, mul_zero, sub_zero, mul_one,
          add_zero, zero_add] using (Complex.normSq_pos.mpr (axisDenominator_ne_zero Q 0)).ne'
      rw [axisCurve_zero_im, div_eq_zero_iff] at h0
      have hb : Q 0 1 * Q 1 1 = 0 := by
        nlinarith only [h0.resolve_right hd]
      rw [hb, mul_zero]
    · have hd : Q 0 0 ^ 2 + Q 1 0 ^ 2 ≠ 0 := by
        simpa only [axisDenominator, Complex.normSq_apply, pow_two,
          show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_self, mul_zero, mul_one,
          add_zero, zero_add, zero_sub, neg_mul_neg, add_comm] using (Complex.normSq_pos.mpr (axisDenominator_ne_zero Q 1)).ne'
      rw [axisCurve_one_im, div_eq_zero_iff] at h1
      have hb : Q 0 0 * Q 1 0 = 0 := by
        nlinarith only [h1.resolve_right hd]
      rw [hb, zero_mul]
  have hBVal := frameTranslation_val Q (traceLength δ)
  have hb01 : B 0 1 = -2 * Q 0 0 * Q 0 1 * Real.sinh (traceLength δ / 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hBVal
  have hb10 : B 1 0 = 2 * Q 1 0 * Q 1 1 * Real.sinh (traceLength δ / 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hBVal
  have hProd : B 0 1 * B 1 0 = 0 := by
    rw [hb01, hb10]
    calc
      _ = -4 * ((Q 0 0 * Q 1 0) * (Q 0 1 * Q 1 1)) * Real.sinh (traceLength δ / 2) ^ 2 := by ring
      _ = 0 := by rw [hProducts]; ring
  have hoff := offDiagonal_zero_iff_of_signed_diagonal_mem D (traceLength γ)
    (traceLength_pos γ hγ).ne' hAm B hBm
  have hEOff : E 0 1 = 0 ∧ E 1 0 = 0 := by
    have hBOff : B 0 1 = 0 ∧ B 1 0 = 0 := by
      rcases mul_eq_zero.mp hProd with h | h
      · exact ⟨h, hoff.mp h⟩
      · exact ⟨hoff.mpr h, h⟩
    rcases hE with he | he
    · simpa [he] using hBOff
    · simpa [he] using hBOff
  have hAOff : A 0 1 = 0 ∧ A 1 0 = 0 := by
    have he : A = diagonal (traceLength γ) ∨ A = -diagonal (traceLength γ) := by
      change P⁻¹ * (γ : SL(2, ℝ)) * P = diagonal (traceLength γ) ∨
        P⁻¹ * (γ : SL(2, ℝ)) * P = -diagonal (traceLength γ)
      let M := Axial.diagonal (traceLength γ)
      have hm : P⁻¹ * (P * M * P⁻¹) * P = M := by group
      rcases conjugator_spec γ hγ with h | h
      · exact Or.inl ((congrArg (fun d : SL(2, ℝ) => P⁻¹ * d * P) h).trans hm)
      · exact Or.inr ((congrArg (fun d : SL(2, ℝ) => P⁻¹ * d * P) h).trans
          (by simpa only [mul_neg, neg_mul] using congrArg Neg.neg hm))
    rcases he with he | he
    all_goals simp [he, Axial.diagonal, Matrix.SpecialLinearGroup.diag2_coe']
  have hComm : E * A = A * E := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hAOff.1, hAOff.2, hEOff.1, hEOff.2, mul_comm]
  have hc : Commute η γ := by
    change η * γ = γ * η
    apply Subtype.ext
    have he := congrArg (fun z : SL(2, ℝ) => P * z * P⁻¹) hComm
    change (η : SL(2, ℝ)) * (γ : SL(2, ℝ)) = (γ : SL(2, ℝ)) * (η : SL(2, ℝ))
    convert he using 1 <;> dsimp [A, E] <;> group
  have hpη : ∀ e : Γ, ∀ k : ℕ, 2 ≤ k → e ^ k ≠ η := by
    intro e k hk he
    apply hpδ (b⁻¹ * e * b) k hk
    calc
      _ = b⁻¹ * e ^ k * b := by
        simpa only [inv_inv] using (conj_pow (i := k) (a := b⁻¹) (b := e))
      _ = δ := by rw [he]; dsimp [η]; group
  obtain ⟨n, hn⟩ := (commute_iff_zpow_of_primitive_root Γ γ γ hγ hpγ 1
    (by norm_num) (by simp) η).mp hc
  exact eq_or_inv_of_primitive_zpow γ η hpη n hn

end WP.Geometry.HyperbolicModel.FreeLoops

end StraightGeodesicIntersectionCount

noncomputable section KleinGeodesicCrossingChart

/-! Exact local coordinates for two genuine intersecting geodesics in the
same Klein chart. -/

set_option autoImplicit false

open Set Metric _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet

/-- Two actual complete geodesics with only one common point have a
coordinate-axis chart at that point in the original upper half-plane. -/
theorem kleinGeodesic_crossAt (P Q : SL(2, ℝ)) (p : ℍ)
    (hp : p ∈ range (conjugateAxis P) ∩ range (conjugateAxis Q))
    (hUnique : ∀ z ∈ range (conjugateAxis P) ∩ range (conjugateAxis Q), z = p) :
    CrossAt (range (conjugateAxis P)) (range (conjugateAxis Q)) p := by
  let f := boundaryAxisAffine P
  let g := boundaryAxisAffine Q
  let L : ℂ →L[ℝ] ℝ × ℝ := g.contLinear.prod f.contLinear
  let z := klein p
  have hf0 : f z = 0 := (boundaryAxisAffine_zero_iff P p).mpr hp.1
  have hg0 : g z = 0 := (boundaryAxisAffine_zero_iff Q p).mpr hp.2
  have hCoord (w : ℂ) : L (w - z) = (g w, f w) := by
    apply Prod.ext
    · change g.contLinear (w - z) = g w
      simpa only [vsub_eq_sub, hg0, sub_zero] using g.contLinear_map_vsub w z
    · change f.contLinear (w - z) = f w
      simpa only [vsub_eq_sub, hf0, sub_zero] using f.contLinear_map_vsub w z
  have hz : ‖z‖ < 1 := by
    have := (kleinHomeomorph p).property
    exact mem_ball_zero_iff.mp this
  have hker (v : ℂ) (hv : L v = 0) : v = 0 := by
    let ε := (1 - ‖z‖) / (‖v‖ + 1)
    have hε : 0 < ε := div_pos (sub_pos.mpr hz) (by positivity)
    let w := z + ε • v
    have hw : w ∈ ball (0 : ℂ) 1 := by
      apply mem_ball_zero_iff.mpr
      have ht : ε * (‖v‖ + 1) = 1 - ‖z‖ := div_mul_cancel₀ _ (by positivity)
      have hn := norm_add_le z (ε • v)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε] at hn
      change ‖z + ε • v‖ < 1
      linarith only [hn, ht, hε]
    let y := kleinHomeomorph.symm ⟨w, hw⟩
    have hy : klein y = w := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w, hw⟩)
    have hW : (g w, f w) = (0 : ℝ × ℝ) := by
      rw [← hCoord]
      have hsub : w - z = ε • v := by dsimp [w]; abel
      rw [hsub, map_smul, hv, smul_zero]
    have hy' : y = p :=
      hUnique y ⟨(boundaryAxisAffine_zero_iff P y).mp (by rw [hy]; exact congrArg Prod.snd hW),
        (boundaryAxisAffine_zero_iff Q y).mp (by rw [hy]; exact congrArg Prod.fst hW)⟩
    have he : z + ε • v = z + 0 := by
      change w = z + 0
      rw [add_zero, ← hy, hy']
    exact (smul_eq_zero.mp (add_left_cancel he)).resolve_left hε.ne'
  have hL : Function.Injective L := by
    intro x y h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, h, sub_self]
  have hS : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := ℂ) (V₂ := ℝ × ℝ) (by simp [Complex.finrank_real_complex])
      (f := L.toLinearMap)).mp hL
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL)
    (LinearMap.range_eq_top.mpr hS)
  have hk : IsOpenEmbedding klein :=
    isOpen_ball.isOpenEmbedding_subtypeVal.comp kleinHomeomorph.isOpenEmbedding
  let e := (hk.toOpenPartialHomeomorph klein).trans
    ((Homeomorph.subRight z).trans E.toHomeomorph).toOpenPartialHomeomorph
  have he (x : ℍ) : e x = (g (klein x), f (klein x)) := hCoord (klein x)
  refine ⟨e, by simp [e, OpenPartialHomeomorph.trans_source, hk.toOpenPartialHomeomorph_source],
    ?_, fun x _ => ?_⟩
  · rw [he]
    exact Prod.ext hg0 hf0
  · rw [he]
    exact ⟨(boundaryAxisAffine_zero_iff P x).symm, (boundaryAxisAffine_zero_iff Q x).symm⟩

end WP.V5.Local.ConformalWitness.IntersectionCandidate

end KleinGeodesicCrossingChart

noncomputable section ActualStraightenedLiftCrossing

/-! Lift the specified original crossing to obtain two alternating axes,
then descend the crossing of the actual primitive geodesics. -/

set_option autoImplicit false

open Set _root_.Topology WP.External.ShortLoopStraighteningGeometry
open WP.Topology.PeriodicPathLift
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem axis_range_of_conjugate_or_inverse (γ δ c : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hc : δ = c * γ * c⁻¹ ∨ δ = c * γ⁻¹ * c⁻¹) :
    range (hyperbolicAxis δ hδ) =
      range (fun t : ℝ => (c : SL(2, ℝ)) • hyperbolicAxis γ hγ t) := by
  let a := hyperbolicAxis γ hγ
  let L := translationLength (γ : SL(2, ℝ))
  have hL : 0 < L := Classification.translationLength_pos γ hγ
  have ha : Isometry a := isometry_hyperbolicAxis γ hγ
  rcases hc with hc | hc
  · have ht (t : ℝ) : (δ : SL(2, ℝ)) • ((c : SL(2, ℝ)) • a t) =
        (c : SL(2, ℝ)) • a (t + L) := by
      rw [hc]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]
      rw [show (γ : SL(2, ℝ)) • a t = a (t + L) from hyperbolicAxis_translates γ hγ t]
    exact (range_axis_eq δ hδ _ ((isometry_smul ℍ (c : SL(2, ℝ))).comp ha) L hL ht).symm
  · have ha' : Isometry (fun t : ℝ => a (-t)) :=
      ha.comp (Isometry.of_dist_eq (fun s t => by simp only [dist_neg_neg]))
    have ht (t : ℝ) : (δ : SL(2, ℝ)) • ((c : SL(2, ℝ)) • a (-t)) =
        (c : SL(2, ℝ)) • a (-(t + L)) := by
      rw [hc]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]
      rw [inverse_axis_translates γ a L (hyperbolicAxis_translates γ hγ) t]
    have h := range_axis_eq δ hδ _ ((isometry_smul ℍ (c : SL(2, ℝ))).comp ha') L hL ht
    change range (fun t : ℝ => (c : SL(2, ℝ)) • a (-t)) = range (hyperbolicAxis δ hδ) at h
    rw [WP.Geometry.HyperbolicModel.Axial.Uniqueness.Quotient.range_reverse (fun t : ℝ => (c : SL(2, ℝ)) • a t)] at h
    exact h.symm

private theorem alternating_axis_not_conjugate
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ δ b : Γ) (hEndF : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hpγ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ γ)
    (ha : (axisCurve (endpointFrame Γ γ δ b hγ hδ) 0).im *
      (axisCurve (endpointFrame Γ γ δ b hγ hδ) 1).im < 0)
    (s t : ℝ) (hMeet : hyperbolicAxis γ hγ s = (b : SL(2, ℝ)) • hyperbolicAxis δ hδ t) :
    ¬∃ c : Γ, δ = c * γ * c⁻¹ ∨ δ = c * γ⁻¹ * c⁻¹ := by
  rintro ⟨c, hc⟩
  let A := hyperbolicAxis γ hγ
  let B := hyperbolicAxis δ hδ
  let Q := endpointFrame Γ γ δ b hγ hδ
  have hRange := axis_range_of_conjugate_or_inverse Γ γ δ c hγ hδ hc
  obtain ⟨r, hr⟩ : B t ∈ range (fun t : ℝ => (c : SL(2, ℝ)) • A t) :=
    hRange ▸ mem_range_self t
  have h : A s = ((b * c : Γ) : SL(2, ℝ)) • A r := by
    change A s = (b : SL(2, ℝ)) • B t at hMeet
    rw [hMeet, ← hr]
    exact (mul_smul _ _ _).symm
  obtain ⟨n, hn⟩ := simple_axis_intersection_deck_power Γ f hf F hF γ hEndF hγ hpγ (b * c) s r h
  have hA (w : ℝ) : (b : SL(2, ℝ)) • B w ∈ range A := by
    obtain ⟨v, hv⟩ : B w ∈ range (fun t : ℝ => (c : SL(2, ℝ)) • A t) :=
      hRange ▸ mem_range_self w
    refine ⟨v + n * translationLength (γ : SL(2, ℝ)), ?_⟩
    rw [← zpow_smul_axis γ A _ (hyperbolicAxis_translates γ hγ), ← hv]
    change ((γ ^ n : Γ) : SL(2, ℝ)) • A v = (b : SL(2, ℝ)) • ((c : SL(2, ℝ)) • A v)
    rw [← hn]
    exact mul_smul _ _ _
  obtain ⟨r', hr'⟩ := hA (t + 1)
  have hs := alternating_axis_meeting_unique Q ha
    (axis_meeting_normalized Γ hγ hδ hMeet)
    (axis_meeting_normalized Γ hγ hδ hr')
  have he : A s = A r' := congrArg (fun z : ℍ => conjugator γ hγ • z) hs
  have hEq : (b : SL(2, ℝ)) • B t = (b : SL(2, ℝ)) • B (t + 1) :=
    hMeet.symm.trans (he.trans hr')
  have ht := (isometry_hyperbolicAxis δ hδ).injective ((isometry_smul ℍ (b : SL(2, ℝ))).injective hEq)
  linarith

private theorem axes_meet_of_alternating (γ δ b : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (ha : (axisCurve (endpointFrame Γ γ δ b hγ hδ) 0).im *
      (axisCurve (endpointFrame Γ γ δ b hγ hδ) 1).im < 0) :
    ∃ s t : ℝ, hyperbolicAxis γ hγ s = (b : SL(2, ℝ)) • hyperbolicAxis δ hδ t := by
  let Q := endpointFrame Γ γ δ b hγ hδ
  have hd0 : 0 < Q 0 1 ^ 2 + Q 1 1 ^ 2 := by
    have h := Complex.normSq_pos.mpr (axisDenominator_ne_zero Q 0)
    simpa [axisDenominator, Complex.normSq_apply, pow_two] using h
  have hd1 : 0 < Q 0 0 ^ 2 + Q 1 0 ^ 2 := by
    have h := Complex.normSq_pos.mpr (axisDenominator_ne_zero Q 1)
    simpa [axisDenominator, Complex.normSq_apply, pow_two, add_comm] using h
  change (axisCurve Q 0).im * (axisCurve Q 1).im < 0 at ha
  rw [axisCurve_zero_im, axisCurve_one_im, ← mul_div_mul_comm] at ha
  have hp := (div_lt_iff₀ (mul_pos hd0 hd1)).mp ha
  rw [zero_mul] at hp
  have hp' : (Q 0 0 * Q 1 0) * (Q 0 1 * Q 1 1) < 0 := by nlinarith only [hp]
  obtain ⟨_, ⟨s, rfl⟩, ⟨t, ht⟩⟩ := axis_intersection_of_coefficient_product_neg Q hp'
  exact ⟨s, t, axis_meeting_of_normalized Γ hγ hδ ht.symm⟩

private theorem primitive_wholeLift_range (u : PrimitiveAxis (DeckGroup Γ) univ) :
    range (wholeLift Γ (primitiveLift Γ u) ((deckEquiv Γ).symm u.deck)
      (primitiveLift_endpoints Γ u)) = range u.axis := by
  let γ := (deckEquiv Γ).symm u.deck
  have hd : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have ht (s : ℝ) : (γ : SL(2, ℝ)) • u.axis s = u.axis (s + u.period) := by
    have h := u.translates s
    rw [hd, deckEquiv_apply] at h
    exact h
  have h (t : ℝ) : wholeLift Γ (primitiveLift Γ u) γ
      (primitiveLift_endpoints Γ u) t = u.axis (t * u.period) := by
    change ((deckHomeomorph Γ γ) ^ Int.floor t)
      (u.axis ((Int.fract t) * u.period)) = u.axis (t * u.period)
    rw [← map_zpow]
    change ((γ : SL(2, ℝ)) ^ Int.floor t) • u.axis (Int.fract t * u.period) =
      u.axis (t * u.period)
    rw [zpow_smul_axis γ u.axis u.period ht, ← add_mul, Int.fract_add_floor]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t * u.period, (h t).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t / u.period, ?_⟩
    rw [h, div_mul_cancel₀ _ u.period_pos.ne']

private theorem primitive_projected_trace (u : PrimitiveAxis (DeckGroup Γ) univ) :
    (primitiveLoop Γ u).trace = OrbitSurface.projection Γ '' range u.axis := by
  rw [← primitive_wholeLift_range Γ u, ← range_comp]
  exact (wholeLift_projected_trace Γ (primitiveLoop Γ u) (primitiveLift Γ u)
    (fun _ => rfl) ((deckEquiv Γ).symm u.deck) (primitiveLift_endpoints Γ u)).symm

private theorem primitive_crossing_from_lift_chart [T2Space (OrbitSurface Γ)]
    (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (hu : (primitiveLoop Γ u).Simple) (hv : (primitiveLoop Γ v).Simple)
    (b : Γ) (z : ℍ)
    (h : CrossAt (range u.axis) ((fun w : ℍ => (b : SL(2, ℝ)) • w) '' range v.axis) z) :
    CrossAt (primitiveLoop Γ u).trace (primitiveLoop Γ v).trace (OrbitSurface.projection Γ z) := by
  let γ := (deckEquiv Γ).symm u.deck
  let δ := (deckEquiv Γ).symm v.deck
  let U := wholeLift Γ (primitiveLift Γ u) γ (primitiveLift_endpoints Γ u)
  let V := wholeLift Γ (primitiveLift Γ v) δ (primitiveLift_endpoints Γ v)
  let B : ℍ ≃ₜ ℍ := Homeomorph.smul (b : SL(2, ℝ))
  have hCover : IsQuotientCoveringMap (OrbitSurface.projection Γ) Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hLocal : IsLocalHomeomorph (OrbitSurface.projection Γ) :=
    hCover.isCoveringMap.isLocalHomeomorph
  have h' : CrossAt (range U) (B '' range V) z := by
    rw [show range U = range u.axis from primitive_wholeLift_range Γ u,
      show range V = range v.axis from primitive_wholeLift_range Γ v]
    exact h
  have hChart := h'
  obtain ⟨e, he, h0, htr⟩ := hChart
  have hz : z ∈ range U ∩ (B '' range V) := by
    refine ⟨(htr z he).1.mpr ?_, (htr z he).2.mpr ?_⟩ <;> simp [h0]
  obtain ⟨s, hs⟩ := hz.1
  obtain ⟨w, ⟨t, rfl⟩, ht⟩ := hz.2
  obtain ⟨A, hA, hzA, hAE⟩ := wholeLift_original_trace_germ Γ hLocal
    (primitiveLoop Γ u) hu (primitiveLift Γ u) (fun _ => rfl) γ (primitiveLift_endpoints Γ u) s
  obtain ⟨C, hC, hzC, hCE⟩ := wholeLift_original_trace_germ Γ hLocal
    (primitiveLoop Γ v) hv (primitiveLift Γ v) (fun _ => rfl) δ (primitiveLift_endpoints Γ v) t
  apply crossAt_project_local_germs hLocal z h' (A ∩ B.symm ⁻¹' C)
    (hA.inter (hC.preimage B.symm.continuous))
  · exact ⟨hs ▸ hzA, by change B.symm z ∈ C; rw [← ht, B.symm_apply_apply]; exact hzC⟩
  · intro x hx
    refine ⟨hAE x hx.1, ?_⟩
    have he' : OrbitSurface.projection Γ (B.symm x) = OrbitSurface.projection Γ x :=
      OrbitSurface.projection_smul Γ b⁻¹ x
    rw [← he', hCE _ hx.2]
    constructor
    · exact fun h => ⟨B.symm x, h, B.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [B.symm_apply_apply] using hy

/-- The generic conjunct uses the original simple parameterized curves
and the specified straight representatives in the very same quotient. -/
theorem primitiveSingleCrossing_of_original_lifts : PrimitiveSingleCrossingTarget := by
  intro Γ _ _ f g u v hf hg hfg hu hv hfu hgv
  obtain ⟨p, hp, hCross⟩ := hfg
  let γ := (deckEquiv Γ).symm u.deck
  let δ := (deckEquiv Γ).symm v.deck
  have hdU : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hdV : v.deck = deckEquiv Γ δ := ((deckEquiv Γ).apply_symm_apply v.deck).symm
  have hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val| := representedAxis_hyperbolic Γ u γ hdU
  have hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val| := representedAxis_hyperbolic Γ v δ hdV
  obtain ⟨F, hF, hEndF⟩ := exists_lift_of_freelyHomotopic Γ (primitiveLoop Γ u) f hfu
    (primitiveLift Γ u) rfl γ (primitiveLift_endpoints Γ u)
  obtain ⟨H, hH, hEndH⟩ := exists_lift_of_freelyHomotopic Γ (primitiveLoop Γ v) g hgv
    (primitiveLift Γ v) rfl δ (primitiveLift_endpoints Γ v)
  have hFu := congrFun hF
  have hHu := congrFun hH
  have hpγ := primitive_of_simple_hyperbolic_lift Γ f hf F hFu γ hEndF hγ
  have hpδ := primitive_of_simple_hyperbolic_lift Γ g hg H hHu δ hEndH hδ
  let G := wholeLift Γ F γ hEndF
  let K := wholeLift Γ H δ hEndH
  have hp' : p ∈ f.trace ∩ g.trace := hp.symm ▸ mem_singleton p
  obtain ⟨s, hs⟩ : p ∈ range (fun t : ℝ => OrbitSurface.projection Γ (G t)) :=
    (wholeLift_projected_trace Γ f F hFu γ hEndF).symm ▸ hp'.1
  obtain ⟨t, ht⟩ : p ∈ range (fun t : ℝ => OrbitSurface.projection Γ (K t)) :=
    (wholeLift_projected_trace Γ g H hHu δ hEndH).symm ▸ hp'.2
  obtain ⟨b, hb'⟩ := (OrbitSurface.projection_eq_iff Γ (K t) (G s)).mp (ht.trans hs.symm)
  have hb : G s = (b : SL(2, ℝ)) • K t := hb'.symm
  have hn := original_lift_crossing_not_aligned Γ f g hf hg ⟨p, hp, hCross⟩
    F H hFu hHu γ δ b hEndF hEndH hγ s t hb
  have hOne : range G ∩ (fun y : ℍ => (b : SL(2, ℝ)) • y) '' range K = {G s} := by
    ext x
    constructor
    · rintro ⟨⟨r, rfl⟩, _, ⟨w, rfl⟩, hr⟩
      apply mem_singleton_iff.mpr
      by_contra hne
      exact hn (old_crossings_conjugate_endpoints Γ f g hf hg p hp F H hFu hHu
        γ δ hEndF hEndH hγ hpγ hpδ b hb hr.symm hne)
    · rintro rfl
      exact ⟨mem_range_self s, K t, mem_range_self t, hb.symm⟩
  have hCover : IsQuotientCoveringMap (OrbitSurface.projection Γ) Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hLocal : IsLocalHomeomorph (OrbitSurface.projection Γ) :=
    hCover.isCoveringMap.isLocalHomeomorph
  have hCrossG : CrossAt f.trace g.trace (OrbitSurface.projection Γ (G s)) := by
    rw [show OrbitSurface.projection Γ (G s) = p from hs]
    exact hCross
  have hLift := crossAt_original_wholeLifts Γ hLocal f g hf hg
    F H hFu hHu γ δ hEndF hEndH b s t hb hCrossG
  have hz (j : unitInterval) (hj : j = 0 ∨ j = 1) :
      (axisCurve (endpointFrame Γ γ δ b hγ hδ) j).im ≠ 0 := by
    intro h
    apply hn (aligned_primitive_of_shared_ideal_endpoint Γ γ δ b hγ hδ hpγ hpδ ?_)
    rcases hj with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  have hAlt := periodic_lifts_alternate_of_single_crossing γ δ b hγ hδ G K
    (wholeLift_add_one Γ F γ hEndF) (wholeLift_add_one Γ H δ hEndH)
    (wholeLift_injective Γ f hf F hFu γ hEndF hγ)
    (wholeLift_injective Γ g hg H hHu δ hEndH hδ)
    (G s) hOne hLift (hz 0 (Or.inl rfl)) (hz 1 (Or.inr rfl))
  obtain ⟨a, d, hMeet⟩ := axes_meet_of_alternating Γ γ δ b hγ hδ hAlt
  have hDistinct := alternating_axis_not_conjugate Γ f hf F hFu γ δ b
    hEndF hγ hδ hpγ hAlt a d hMeet
  have hSub := straightProjectedAxes_inter_subsingleton Γ f g hf hg p hp
    F H hFu hHu γ δ hEndF hEndH hγ hδ hpγ hpδ hDistinct
  let z := hyperbolicAxis γ hγ a
  let P := conjugator γ hγ
  let Q := (b : SL(2, ℝ)) * conjugator δ hδ
  have hU : range u.axis = range (conjugateAxis P) := representedAxis_range_eq Γ u γ hγ hdU
  have hV : (fun x : ℍ => (b : SL(2, ℝ)) • x) '' range v.axis =
      range (conjugateAxis Q) := by
    rw [representedAxis_range_eq Γ v δ hδ hdV, ← range_comp]
    congr 1
    funext a
    exact (mul_smul _ _ _).symm
  have hAt : z ∈ range (conjugateAxis P) ∩ range (conjugateAxis Q) := by
    exact ⟨mem_range_self a, d, by simpa only [Q, z, hyperbolicAxis, conjugateAxis, mul_smul] using hMeet.symm⟩
  have hUnique (x : ℍ) (hx : x ∈ range (conjugateAxis P) ∩ range (conjugateAxis Q)) :
      x = z := by
    obtain ⟨⟨a', ha'⟩, d', hd'⟩ := hx
    have hMeet' : hyperbolicAxis γ hγ a' = (b : SL(2, ℝ)) • hyperbolicAxis δ hδ d' := by
      simpa only [P, Q, hyperbolicAxis, conjugateAxis, mul_smul] using ha'.trans hd'.symm
    have he := alternating_axis_meeting_unique (endpointFrame Γ γ δ b hγ hδ) hAlt
      (axis_meeting_normalized Γ hγ hδ hMeet') (axis_meeting_normalized Γ hγ hδ hMeet)
    exact ha'.symm.trans (congrArg (fun w : ℍ => P • w) he)
  have hLocalCross := kleinGeodesic_crossAt P Q z hAt hUnique
  rw [← hU, ← hV] at hLocalCross
  refine ⟨OrbitSurface.projection Γ z, ?_, primitive_crossing_from_lift_chart Γ u v hu hv b z hLocalCross⟩
  rw [primitive_projected_trace Γ u, primitive_projected_trace Γ v,
    representedAxis_range_eq Γ u γ hγ hdU, representedAxis_range_eq Γ v δ hδ hdV]
  have hPoint : OrbitSurface.projection Γ z ∈
      OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ) ∩
      OrbitSurface.projection Γ '' range (hyperbolicAxis δ hδ) := by
    refine ⟨⟨z, mem_range_self a, rfl⟩, _, mem_range_self d, ?_⟩
    exact (OrbitSurface.projection_smul Γ b _).symm.trans
      (congrArg (OrbitSurface.projection Γ) hMeet.symm)
  ext q
  constructor
  · exact fun h => mem_singleton_iff.mpr (hSub h hPoint)
  · rintro rfl
    exact hPoint

/-- Two distinct simple original primitive axes cross transversely at
every projected intersection. Distinctness excludes coincident full lifts. -/
theorem primitive_crossAt_of_distinct_class [T2Space (OrbitSurface Γ)]
    (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (hu : (primitiveLoop Γ u).Simple) (hv : (primitiveLoop Γ v).Simple)
    (hne : Classes.classOf Γ u ≠ Classes.classOf Γ v)
    (p : OrbitSurface Γ) (hp : p ∈ (primitiveLoop Γ u).trace ∩ (primitiveLoop Γ v).trace) :
    CrossAt (primitiveLoop Γ u).trace (primitiveLoop Γ v).trace p := by
  rw [primitive_projected_trace Γ u,primitive_projected_trace Γ v] at hp
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := hp.1
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := hp.2
  obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff Γ (v.axis t) (u.axis s)).mp (ht.trans hs.symm)
  let z := u.axis s
  let V := (fun w : ℍ => (b : SL(2, ℝ)) • w) '' range v.axis
  have hAt : z ∈ range u.axis ∩ V :=
    ⟨mem_range_self s,v.axis t,mem_range_self t,hb⟩
  have hUnique (w : ℍ) (hw : w ∈ range u.axis ∩ V) : w = z := by
    obtain ⟨r,hr⟩ := hw.1
    obtain ⟨_,⟨q,rfl⟩,hq⟩ := hw.2
    by_contra hNot
    have hqt : q ≠ t := by
      intro he
      exact hNot (hq.symm.trans (he ▸ hb))
    have hSub := WP.V5.Stage1.FinitePrimitive.translated_axis_subset_of_two_contacts
      Γ u v b hqt (hq.trans hr.symm) hb
    exact hne (WP.V5.Stage1.CoreAmbientCut.class_eq_of_translated_axis Γ u v b hSub)
  obtain ⟨P,hP⟩ := WP.V5.Stage1.PrimitiveNetwork.raw_axis_frame Γ u
  obtain ⟨R,hR⟩ := WP.V5.Stage1.PrimitiveNetwork.raw_axis_frame Γ v
  let Q := (b : SL(2, ℝ)) * R
  have hQ : V = range (conjugateAxis Q) := by
    change (fun w : ℍ => (b : SL(2, ℝ)) • w) '' range v.axis = _
    rw [hR,← range_comp]
    congr 1
    funext w
    exact (mul_smul _ _ _).symm
  have hLocal := kleinGeodesic_crossAt P Q z (by simpa only [← hP,← hQ] using hAt)
    (fun w hw => hUnique w (by simpa only [hP,hQ] using hw))
  rw [← hP,← hQ] at hLocal
  exact hs ▸ primitive_crossing_from_lift_chart Γ u v hu hv b z hLocal

#print axioms primitive_crossAt_of_distinct_class

/-- Any two distinct primitive straightened curves have at most the
intersections of their original simple loop representatives, in the
same quotient and with the very same primitive deck classes. -/
theorem primitive_straightening_inter_embedding
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (hfu : (primitiveLoop Γ u).FreelyHomotopic f)
    (hgv : (primitiveLoop Γ v).FreelyHomotopic g)
    (hDistinct : ¬ conjugateOrInverse u.deck v.deck) :
    Nonempty (↥((primitiveLoop Γ u).trace ∩ (primitiveLoop Γ v).trace) ↪
      ↥(f.trace ∩ g.trace)) := by
  let γ := (deckEquiv Γ).symm u.deck
  let δ := (deckEquiv Γ).symm v.deck
  have hdU : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hdV : v.deck = deckEquiv Γ δ := ((deckEquiv Γ).apply_symm_apply v.deck).symm
  have hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val| := representedAxis_hyperbolic Γ u γ hdU
  have hδ : 2 < |Matrix.trace (δ : SL(2,ℝ)).val| := representedAxis_hyperbolic Γ v δ hdV
  obtain ⟨F,hF,hEndF⟩ := exists_lift_of_freelyHomotopic Γ (primitiveLoop Γ u) f hfu
    (primitiveLift Γ u) rfl γ (primitiveLift_endpoints Γ u)
  obtain ⟨H,hH,hEndH⟩ := exists_lift_of_freelyHomotopic Γ (primitiveLoop Γ v) g hgv
    (primitiveLift Γ v) rfl δ (primitiveLift_endpoints Γ v)
  have hpγ := primitive_of_simple_hyperbolic_lift Γ f hf F (congrFun hF) γ hEndF hγ
  have hpδ := primitive_of_simple_hyperbolic_lift Γ g hg H (congrFun hH) δ hEndH hδ
  have hNe : ¬ ∃ c : Γ, δ = c*γ*c⁻¹ ∨ δ = c*γ⁻¹*c⁻¹ := by
    rintro ⟨c,h | h⟩
    · exact hDistinct ⟨deckEquiv Γ c,Or.inl (by
        rw [hdU,hdV,h,map_mul,map_mul,map_inv])⟩
    · exact hDistinct ⟨deckEquiv Γ c,Or.inr (by
        rw [hdU,hdV,h,map_mul,map_mul,map_inv,map_inv])⟩
  rw [primitive_projected_trace Γ u,primitive_projected_trace Γ v,
    representedAxis_range_eq Γ u γ hγ hdU,representedAxis_range_eq Γ v δ hδ hdV]
  exact straightProjectedAxes_inter_embedding Γ f g hf hg F H (congrFun hF) (congrFun hH)
    γ δ hEndF hEndH hγ hδ hpγ hpδ hNe

#print axioms primitive_straightening_inter_embedding

end WP.V5.Local.ConformalWitness.IntersectionCandidate

end ActualStraightenedLiftCrossing
