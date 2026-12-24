import Papers.WP.Proof.Analysis.Painleve.GermSectionCompatibility

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set

/-- The parameters of an affine complex line lying in a convex set form a
convex real set. This retains zero directions as well. -/
theorem convex_line_preimage {U : Set ℂ} (hU : Convex ℝ U) (z₀ d : ℂ) :
    Convex ℝ {t : ℝ | z₀+(t : ℂ)*d∈U} := by
  convert (hU.translate_preimage_right z₀).linear_preimage (LinearMap.toSpanSingleton ℝ ℂ d) using 1
  ext t
  simp only [mem_ofPred_eq,mem_preimage,LinearMap.toSpanSingleton_apply,Complex.real_smul]

/-- A whole existing affine line lift agrees with a genuine section on every
part of the line inside its convex domain, once anchored at one common point.
No regularity is assumed along the intervening line: actual pole germs are allowed. -/
theorem line_section_agrees {U : Set ℂ} (F : C(U,SolutionGerm))
    (hU : Convex ℝ U) (hpoint : ∀ z, (F z).point=(z : ℂ))
    {Γ : ℝ → SolutionGerm} {z₀ d : ℂ} {a b c : ℝ}
    (hΓ : ContinuousOn Γ (Icc a b))
    (hbase : ∀ t∈Icc a b, (Γ t).point=z₀+(t : ℂ)*d)
    (hc : c∈Icc a b) (hcin : z₀+(c : ℂ)*d∈U)
    (hinit : Γ c=F ⟨z₀+(c : ℂ)*d,hcin⟩) :
    ∀ t∈Icc a b, ∀ htU : z₀+(t : ℂ)*d∈U,
      Γ t=F ⟨z₀+(t : ℂ)*d,htU⟩ := by
  let S := Icc a b ∩ {t : ℝ | z₀+(t : ℂ)*d∈U}
  have hS : IsPreconnected S := ((convex_Icc a b).inter (convex_line_preimage hU z₀ d)).isPreconnected
  have he := section_eq_existing_lift F (Γ c) hpoint hS
    (hΓ.mono inter_subset_left) (show ContinuousOn (fun t : ℝ => z₀+(t : ℂ)*d) S by fun_prop)
    (show MapsTo (fun t : ℝ => z₀+(t : ℂ)*d) S U from fun _ ht => ht.2)
    (fun t ht => hbase t ht.1) (show c∈S from ⟨hc,hcin⟩) hinit
  intro t ht htU
  have h := he t ⟨ht,htU⟩
  rwa [totalSection_eq F (Γ c) htU] at h

/-- Two convex disk sections anchored to the same actual line lift are
compatible on their full complex overlap as soon as that overlap contains a
point of the existing line. This supplies the real circle-intersection joins. -/
theorem sections_agree_of_common_line_lift {U V : Set ℂ}
    (F : C(U,SolutionGerm)) (G : C(V,SolutionGerm))
    (hU : Convex ℝ U) (hV : Convex ℝ V)
    (hF : ∀ z, (F z).point=(z : ℂ)) (hG : ∀ z, (G z).point=(z : ℂ))
    {Γ : ℝ → SolutionGerm} {z₀ d : ℂ} {a b c₁ c₂ t : ℝ}
    (hΓ : ContinuousOn Γ (Icc a b))
    (hbase : ∀ s∈Icc a b, (Γ s).point=z₀+(s : ℂ)*d)
    (hc₁ : c₁∈Icc a b) (hc₂ : c₂∈Icc a b)
    (h₁ : z₀+(c₁ : ℂ)*d∈U) (h₂ : z₀+(c₂ : ℂ)*d∈V)
    (he₁ : Γ c₁=F ⟨z₀+(c₁ : ℂ)*d,h₁⟩) (he₂ : Γ c₂=G ⟨z₀+(c₂ : ℂ)*d,h₂⟩)
    (ht : t∈Icc a b) (htU : z₀+(t : ℂ)*d∈U) (htV : z₀+(t : ℂ)*d∈V) :
    ∀ z : ↥(U∩V), F ⟨z,z.2.1⟩=G ⟨z,z.2.2⟩ := by
  apply sections_eq_on_preconnected_overlap F G hF hG (hU.inter hV).isPreconnected ⟨htU,htV⟩
  exact (line_section_agrees F hU hF hΓ hbase hc₁ h₁ he₁ t ht htU).symm.trans
    (line_section_agrees G hV hG hΓ hbase hc₂ h₂ he₂ t ht htV)

end WP.Analysis.PainleveGerms.SolutionGerm
