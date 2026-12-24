import Papers.WP.Proof.Geometry.ShortPrimitiveAxis
import Papers.WP.Proof.Geometry.HyperbolicCoincidentPrimitiveClasses
import Papers.WP.Proof.Geometry.HyperbolicBoundedClassRepresentative

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicThin
open HyperbolicMargulis HyperbolicModel HyperbolicModel.Axial Classification AxisClassification
open PrimitiveRoots PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Intersecting short primitive axes represent the same actual unoriented
deck conjugacy class, from Margulis and the proved primitive centralizer. -/
theorem conjugateOrInverse_of_short_axes_meet
    (γ δ : Γ) (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b)
    (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hPs : P < 1/2) (hQs : Q < 1/2)
    (hγ : ∀ t, (γ : SL(2, ℝ)) • a t=a (t+P))
    (hδ : ∀ t, (δ : SL(2, ℝ)) • b t=b (t+Q))
    (hpγ : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η^m ≠ γ)
    (hpδ : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η^m ≠ δ)
    (g : Γ) (s t : ℝ) (he : a s=(g : SL(2, ℝ)) • b t) :
    ∃ c : Γ, δ=c*γ*c⁻¹ ∨ δ=c*γ⁻¹*c⁻¹ := by
  have hhyper := hyperbolic_of_positive_axis γ a ha P hP hγ
  have hdistγ : dist (a s) ((γ : SL(2, ℝ)) • a s)=P := by
    rw [hγ, ha.dist_eq, Real.dist_eq]
    rw [show s-(s+P)= -P by ring, abs_neg, abs_of_pos hP]
  have hdistδ : dist (b t) ((δ : SL(2, ℝ)) • b t)=Q := by
    rw [hδ, hb.dist_eq, Real.dist_eq]
    rw [show t-(t+Q)= -Q by ring, abs_neg, abs_of_pos hQ]
  let η : Γ := g*δ*g⁻¹
  have hηsmall : dist (a s) ((η : SL(2, ℝ)) • a s) < 1/2 := by
    rw [he]
    change dist ((g : SL(2, ℝ)) • b t)
      (((g : SL(2, ℝ))*(δ : SL(2, ℝ))*(g : SL(2, ℝ))⁻¹) • ((g : SL(2, ℝ)) • b t)) < _
    simp only [mul_smul, inv_smul_smul, (isometry_smul ℍ (g : SL(2, ℝ))).dist_eq]
    rwa [hdistδ]
  have hc := deck_commute_of_small_displacement Γ γ η (a s) (by rwa [hdistγ]) hηsmall
  obtain ⟨n,hn⟩ := (commute_iff_zpow_of_primitive_root Γ γ γ hhyper hpγ 1
    (by norm_num) (by simp) η).mp hc.symm
  have hpη : ∀ ξ : Γ, ∀ m : ℕ, 2 ≤ m → ξ^m ≠ η := FreeLoops.primitive_of_conjugate g δ hpδ
  refine ⟨g⁻¹, ?_⟩
  rcases FreeLoops.eq_or_inv_of_primitive_zpow γ η hpη n hn with h | h
  · left
    have he := congrArg (fun k : Γ => g⁻¹*k*g) h
    simp only [η] at he
    convert he using 1 <;> group
  · right
    have he := congrArg (fun k : Γ => g⁻¹*k*g) h
    simp only [η] at he
    convert he using 1 <;> group

/-- The original projected traces of two short raw primitive axes are
disjoint unless their existing actual unoriented classes agree. -/
theorem raw_short_axes_equal_or_disjoint (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (hu : u.period < 1/2) (hv : v.period < 1/2) :
    Classes.classOf Γ u=Classes.classOf Γ v ∨
      Disjoint (OrbitSurface.projection Γ '' range u.axis)
        (OrbitSurface.projection Γ '' range v.axis) := by
  by_cases hd : Disjoint (OrbitSurface.projection Γ '' range u.axis)
      (OrbitSurface.projection Γ '' range v.axis)
  · exact Or.inr hd
  left
  obtain ⟨p,hpu,hpv⟩ := Set.not_disjoint_iff.mp hd
  obtain ⟨z,⟨s,rfl⟩,hs⟩ := hpu
  obtain ⟨w,⟨t,rfl⟩,ht⟩ := hpv
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp (hs.trans ht.symm)
  have hmeet : u.axis s=(g⁻¹ : SL(2, ℝ)) • v.axis t := by
    change (g : SL(2, ℝ)) • u.axis s = v.axis t at hg
    rw [← hg, inv_smul_smul]
  let γ := (deckEquiv Γ).symm u.deck
  let δ := (deckEquiv Γ).symm v.deck
  have hdu : u.deck=deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hdv : v.deck=deckEquiv Γ δ := ((deckEquiv Γ).apply_symm_apply v.deck).symm
  have hγ (r : ℝ) : (γ : SL(2, ℝ)) • u.axis r=u.axis (r+u.period) := by
    have h := u.translates r
    rwa [hdu, deckEquiv_apply] at h
  have hδ (r : ℝ) : (δ : SL(2, ℝ)) • v.axis r=v.axis (r+v.period) := by
    have h := v.translates r
    rwa [hdv, deckEquiv_apply] at h
  have hpγ : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η^m ≠ γ := by
    intro η m hm he
    apply u.primitive (deckEquiv Γ η) m hm
    rw [← map_pow, he, ← hdu]
  have hpδ : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η^m ≠ δ := by
    intro η m hm he
    apply v.primitive (deckEquiv Γ η) m hm
    rw [← map_pow, he, ← hdv]
  obtain ⟨c,hc⟩ := conjugateOrInverse_of_short_axes_meet Γ γ δ u.axis v.axis u.isometry v.isometry
    u.period v.period u.period_pos v.period_pos hu hv hγ hδ hpγ hpδ g⁻¹ s t hmeet
  apply (Classes.class_eq_iff Γ u v).mpr
  refine ⟨deckEquiv Γ c, ?_⟩
  rcases hc with h | h
  · left
    simpa only [map_mul, map_inv, ← hdu, ← hdv] using congrArg (deckEquiv Γ) h
  · right
    simpa only [map_mul, map_inv, ← hdu, ← hdv] using congrArg (deckEquiv Γ) h

/-- Distinct actual short primitive classes have disjoint original traces. -/
theorem short_classes_traces_disjoint (c d : Classes.Primitive Γ)
    (hc : Classes.length Γ c < 2*epsilon) (hd : Classes.length Γ d < 2*epsilon)
    (hne : c ≠ d) : Disjoint (Classes.trace Γ c) (Classes.trace Γ d) := by
  have hc' : (Classes.representative Γ c).period < 1/2 := by
    simpa only [Classes.length, epsilon, show (2:ℝ)*(1/4)=1/2 by norm_num] using hc
  have hd' : (Classes.representative Γ d).period < 1/2 := by
    simpa only [Classes.length, epsilon, show (2:ℝ)*(1/4)=1/2 by norm_num] using hd
  rcases raw_short_axes_equal_or_disjoint Γ (Classes.representative Γ c)
    (Classes.representative Γ d) hc' hd' with he | he
  · exact (hne (by simpa only [Classes.class_representative] using he)).elim
  · exact he

end WP.Geometry.HyperbolicThin
