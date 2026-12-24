import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalPlot

/-! Reading an analytic affine plot in a smooth total-space chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver Position

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {j : Index Y}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Scheme.{0}} [IsAffine U] {a : E} {v : E → Point U} {m : E → Model d}

local notation "T" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "r" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))

variable {J : Model d × ℂ → Point (P.family j).family.prestable.curve}
    {c : Point (P.family j).family.prestable.curve → Model d × ℂ}
    {b : Model d × ℂ}

theorem System.read_plot (h' : System.FamilyGerm (P := P) (j := j) J c b)
    (u : U ⟶ T) (hv : AnalyticPoints v a) (e₀ : v a ≫ u = J b)
    (hm₀ : ∀ᶠ t in 𝓝 a, m t ∈ (P j).coordinates.domain ∧
      (v t ≫ u) ≫ r = (P j).coordinates.point (m t)) :
    let G := fun t => v t ≫ u
    AnalyticAt ℂ (c ∘ G) a ∧ (c ∘ G) a = b ∧
      ∀ᶠ t in 𝓝 a, J ((c ∘ G) t) = G t ∧ ((c ∘ G) t).1 = m t := by
  intro G
  obtain ⟨hd,hr',W,hW,w,hw,B,q,hq,_,hb,hc⟩ := h'
  obtain ⟨p,hp,hp₀,he⟩ := open_read u w hv (e₀.trans hc.self_of_nhds.2.symm)
  have hg : ∀ᶠ t in 𝓝 a, p t ≫ w ≫ r ≫ (P.family j).ground = 𝟙 _ := by
    filter_upwards [hm₀,he] with t ht ht₁
    rw [← Category.assoc,ht₁,← Category.assoc,ht.2]
    exact (P j).coordinates.ground_eq ht.1
  let f := fun t => B.read (p t)
  have hf : AnalyticAt ℂ f a := B.read_analytic hp
  have he₀ : f a = q b := by
    rw [show f a = B.read (p a) from rfl,hp₀,B.read_point hc.self_of_nhds.1]
  let R := q.symm ∘ f
  have ht : AnalyticAt ℂ R a := by
    apply AnalyticAt.comp _ hf
    rw [he₀]
    exact hb
  have ht₀ : R a = b := by
    rw [show R = ⇑q.symm ∘ f from rfl,Function.comp_apply,he₀,q.left_inv hq]
  have ht' := ht.continuousAt.tendsto
  rw [ht₀] at ht'
  have hm : f a ∈ q.target := by rw [he₀]; exact q.map_source hq
  have heq : ∀ᶠ t in 𝓝 a, J (R t) = G t := by
    filter_upwards [ht'.eventually hc,B.recovers hp hg hc.self_of_nhds.1 hp₀,he,
      hf.continuousAt.eventually (q.open_target.eventually_mem hm)] with t hu hv₁ hf₁ hq₁
    have h₀ : q (R t) = B.read (p t) := q.right_inv hq₁
    rw [← hu.2,h₀,← hv₁.2,hf₁]
  have hf' : R =ᶠ[𝓝 a] c ∘ G := by
    filter_upwards [heq,ht'.eventually hr'] with t ht₁ h₁
    rw [Function.comp_apply,← ht₁]
    exact h₁.symm
  refine ⟨ht.congr hf',hf'.eq_of_nhds.symm.trans ht₀,?_⟩
  filter_upwards [heq,hf',ht'.eventually hd,hm₀] with t ht₁ he' h₁ h₂
  rw [← he']
  refine ⟨ht₁,(P j).coordinates.injOn h₁.1 h₂.1 ?_⟩
  rw [← h₁.2,ht₁]
  exact h₂.2

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
