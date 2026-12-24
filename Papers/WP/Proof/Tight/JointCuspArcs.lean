import Papers.WP.Proof.Tight.JointCuspAtlas

/-! The projected crosscuts determine a noninterlacing pairing. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.GenuineChildCut.CuspArcs
open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CutTree WP.V5.Local.Representation
open WP.V5.BoundaryRelabelProposal CuspRun CuspHits CuspReturning CuspSecant CuspPassage

variable {Γ : SurfaceGroup} (a b : ActualSimpleOriginalCurve Γ)
local notation "B" => CuspGuard.singleton b.val
variable (c : Vertex Γ (CuspGuard.singleton b.val)) (H : C(ℍ, ℂ))
local notation "C₀" => componentRegion Γ (B) c
local notation "π" => projection Γ
local notation "τ" => b.val.period
open CuspAtlas

lemma arc (hH : Coordinates b c H) (x y : ℝ) (hxy : x < y)
    (d : Deck Γ) (s t : ℝ) (h : Port a b c d s t)
    (he : Endset a H d s t = {(x : ℂ), (y : ℂ)}) :
    ∃ f : C(I, ℂ), f 0 = x ∧ f 1 = y ∧
      (∀ u ∈ Ioo (0 : I) 1, 0 < (f u).im) ∧ range f ⊆ Span a H d s t := by
  let p := H ∘ lift a d
  let g (u : I) := s + u.val * (t - s)
  have hG (u : I) : g u ∈ Icc s t := by
    dsimp only [g]
    exact ⟨le_add_of_nonneg_right (mul_nonneg u.property.1 (sub_nonneg.mpr h.1.1.le)),
      by nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr h.1.1.le)]⟩
  have hG' (u : I) (hu : u ∈ Ioo (0 : I) 1) : g u ∈ Ioo s t := by
    dsimp only [g]
    have hu' : 0 < u.val ∧ u.val < 1 := hu
    exact ⟨lt_add_of_pos_right s (mul_pos hu'.1 (sub_pos.mpr h.1.1)),
      by nlinarith [mul_pos (sub_pos.mpr hu'.2) (sub_pos.mpr h.1.1)]⟩
  let f : C(I, ℂ) := ⟨p ∘ g, (H.continuous.comp (iso a d).continuous).comp
    (continuous_const.add (continuous_subtype_val.mul continuous_const))⟩
  have h₀ : f 0 = p s := by simp [f, g]
  have h₁ : f 1 = p t := by simp [f, g]
  have hU (u : I) (hu : u ∈ Ioo (0 : I) 1) : 0 < (f u).im :=
    hH.2.1 _ (h.1.2.2.2 _ (hG' u hu))
  have hF (u : I) : f u ∈ Span a H d s t := ⟨_, hG u, rfl⟩
  have hx : (x : ℂ) ∈ ({p s, p t} : Set ℂ) := he.symm.subset (by simp)
  have hy : (y : ℂ) ∈ ({p s, p t} : Set ℂ) := he.symm.subset (by simp)
  have hn : (x : ℂ) ≠ (y : ℂ) := by exact_mod_cast hxy.ne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hn (hx.trans hy.symm)).elim
  · refine ⟨f, h₀.trans hx.symm, h₁.trans hy.symm, hU, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hF u
  · let F : C(I, ℂ) := ⟨fun t => f (unitInterval.symm t), f.continuous.comp
      unitInterval.continuous_symm⟩
    refine ⟨F, ?_, ?_, fun u hu =>
      hU _ (WP.Topology.DiskCrosscut.symm_mem_Ioo hu), ?_⟩
    · simpa [F] using h₁.trans hx.symm
    · simpa [F] using h₀.trans hy.symm
    rintro _ ⟨u, rfl⟩
    exact hF (unitInterval.symm u)
  exact (hn (hx.trans hy.symm)).elim

theorem no_interlace (hH : Coordinates b c H) (x y u v : ℝ)
    (h : Edge a b c H x y) (h' : Edge a b c H u v) (hx : x < u) (hu : u < y)
    (hy : y < v) : False := by
  obtain ⟨hxy, d, s, t, hd, he⟩ := h
  obtain ⟨huv, e, p, q, hp, hq⟩ := h'
  obtain ⟨f, hf, hf', hi, hF⟩ := arc a b c H hH x y hxy d s t hd he
  obtain ⟨g, hg, hg', hj, hG⟩ := arc a b c H hH u v huv e p q hp hq
  obtain ⟨r, _, w, _, hr⟩ := CuspFold.crossing x y u v hx hu hy f g hf hf' hg hg' hi hj
  have hE := CuspAtlas.disjoint a b c H hH d e s t p q hd hp
    ⟨_, hF (mem_range_self r), hG ⟨w, hr.symm⟩⟩
  have hEq := ordered hxy huv (he.symm.trans (hE.trans hq))
  exact hx.ne (congrArg Prod.fst hEq)

lemma interval_ends (hH : Coordinates b c H) (d : Deck Γ) (s t : ℝ) (h : Port a b c d s t) :
    ∃ x y : ℝ, H (lift a d s) = x ∧ H (lift a d t) = y ∧ x ≠ y := by
  obtain ⟨hs, ht⟩ := ends a b c d s t h.1
  have he (r : ℝ) (hr : lift a d r ∈ frontier (C₀)) :
      H (lift a d r) = ((H (lift a d r)).re : ℂ) :=
    Complex.ext (by simp) ((hH.2.2.1 _ hr).trans (Complex.ofReal_im _).symm)
  have he₀ := he s ⟨hs, fun hh => h.1.2.1 (interior_subset hh)⟩
  have he₁ := he t ⟨ht, fun hh => h.1.2.2.1 (interior_subset hh)⟩
  refine ⟨_, _, he₀, he₁, ?_⟩
  intro HE
  obtain ⟨g, hg, _⟩ := hH.2.2.2.2 _ _ (he₀.trans ((congrArg Complex.ofReal HE).trans he₁.symm))
  have hp : (π) (lift a d s) = (π) (lift a d t) :=
    (projection_eq_iff Γ _ _).mpr ⟨g, hg⟩
  have hp' (r : ℝ) : (π) (lift a d r) = (π) (a.val.axis r) := projection_smul Γ d _
  rw [hp', hp'] at hp
  exact h.1.1.ne (CuspSecant.injective a s ⟨le_rfl, lt_add_of_pos_right _ a.val.period_pos⟩
    ⟨h.1.1.le, h.2.2.1⟩ hp)

lemma occupied (hH : Coordinates b c H) (d : Deck Γ) (s t : ℝ) (_h : Port a b c d s t)
    (x : ℝ) (hx : (x : ℂ) ∈ Endset a H d s t) :
    x ∈ times b a := by
  obtain ⟨r, he⟩ : ∃ r : ℝ, H (lift a d r) = (x : ℂ) := by
    rcases Set.mem_insert_iff.mp hx with h' | h'
    · exact ⟨s, h'.symm⟩
    exact ⟨t, (Set.mem_singleton_iff.mp h').symm⟩
  obtain ⟨g, hg, _⟩ := hH.2.2.2.2 _ _ (he.trans (hH.1 x).symm)
  exact ⟨_, mem_range_self r, (projection_eq_iff Γ _ _).mpr ⟨g * d, by
    change ((g : PSL2) * (d : PSL2)) • a.val.axis r = _
    rw [mul_smul]
    exact hg⟩⟩

lemma endpoints (hH : Coordinates b c H) (x y : ℝ) (h : Edge a b c H x y) :
    x ∈ times b a ∧ y ∈ times b a := by
  obtain ⟨_, d, s, t, hd, he⟩ := h
  exact ⟨occupied a b c H hH d s t hd x (by rw [he]; simp),
    occupied a b c H hH d s t hd y (by rw [he]; simp)⟩

theorem cover (hH : Coordinates b c H) (hN : Nontrivial (DownstairsVertex Γ (B)))
    (hc : range b.val.axis ⊆ frontier (C₀))
    (h : ¬ pslConjugateOrInverse b.val.deck a.val.deck) (x : ℝ) (hx : x ∈ times b a) :
    ∃ y, Edge a b c H x y ∨ Edge a b c H y x := by
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hx
  obtain ⟨d, hd⟩ := (projection_eq_iff Γ _ _).mp hr
  have he : lift a d r = b.val.axis x := hd
  obtain ⟨s, t, hh, hT, hle, _, _, hclear⟩ := CuspPassage.select a b h c hc d r ⟨x, he.symm⟩
  have hit : lift a d s ∈ range b.val.axis ∨ lift a d t ∈ range b.val.axis :=
    hh.imp (fun e => ⟨x, (congrArg (lift a d) e).trans he |>.symm⟩)
      (fun e => ⟨x, (congrArg (lift a d) e).trans he |>.symm⟩)
  have hP : Port a b c d s t :=
    ⟨hT, hT.1, short a b hN c d s t hT hit hle, hclear⟩
  obtain ⟨u, v, hu, hv, huv⟩ := interval_ends a b c H hH d s t hP
  have hz : x = u ∨ x = v := by
    have hx' : H (lift a d r) = (x : ℂ) := (congrArg H he).trans (hH.1 x)
    rcases hh with rfl | rfl
    · exact Or.inl (Complex.ofReal_injective (hx'.symm.trans hu))
    exact Or.inr (Complex.ofReal_injective (hx'.symm.trans hv))
  have hh' : ∃ u v, Edge a b c H u v ∧ (x = u ∨ x = v) := by
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact ⟨u, v, ⟨hlt, d, s, t, hP, by rw [Endset, hu, hv]⟩, hz⟩
    exact ⟨v, u, ⟨hgt, d, s, t, hP, by rw [Endset, hu, hv, Set.pair_comm]⟩, hz.symm⟩
  obtain ⟨w, z, hwz, rfl | rfl⟩ := hh'
  · exact ⟨z, Or.inl hwz⟩
  exact ⟨w, Or.inr hwz⟩

theorem shift (hH : Coordinates b c H) (hN : Nontrivial (DownstairsVertex Γ (B)))
    (hc : range b.val.axis ⊆ frontier (C₀))
    (x y : ℝ) (h : Edge a b c H x y) : Edge a b c H (x + (τ)) (y + (τ)) := by
  obtain ⟨hlt, d, s, t, hP, he⟩ := h
  let g := b.val.deck
  have hv : b.val.axis 0 ∈ range b.val.axis := mem_range_self _
  have hv' := frontier_subset_closure (hc hv)
  have hfix := returning b hN c g _ _ hv
    (show (g : PSL2) • b.val.axis 0 ∈ range b.val.axis from
      ⟨_, (b.val.translates 0).symm⟩) hv' hv'
  refine ⟨by linarith, g * d, s, t, ⟨through_move a b c g d hfix _ _ hP.1, hP.2⟩, ?_⟩
  have hh := congrArg (Set.image (fun z : ℂ => z + ((τ) : ℂ))) he
  simpa only [Endset, g, moved, hH.2.2.2.1, image_insert_eq, image_singleton,
    Complex.ofReal_add] using hh

end WP.V5.GenuineChildCut.CuspArcs
end
