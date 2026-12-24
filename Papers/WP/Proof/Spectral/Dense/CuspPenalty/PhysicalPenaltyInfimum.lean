import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalPenaltyProbability

/-! The genuine geodesic infimum of Appendix R, including the whole
surface and every proper marked region on the same WP sample. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Classical ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External
universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n : ℕ}

def wholeSurfacePenalty (g n : ℕ) (β : ℝ) : ℝ :=
  β*n/(2*Real.pi*(2*(g:ℝ)-2+n))

/-- The actual cut-side realization represents every proper connected
geodesic competitor with distinct boundary curves and stable complement.
The complete surface itself carries its original n cusp labels. -/
def markedGeodesicPenaltyInfimum (β : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  sInf ({wholeSurfacePenalty g n β} ∪ Set.range (fun A : MarkedPenaltyCut T X => A.ratio β))

theorem marked_geodesic_penalty_infimum_nonneg (hg : 2 ≤ g) (β : ℝ) (hβ : 0 ≤ β)
    (X : G.Moduli g n (fun _ => 0)) :
    0 ≤ markedGeodesicPenaltyInfimum T β X := by
  unfold markedGeodesicPenaltyInfimum
  apply le_csInf ⟨wholeSurfacePenalty g n β, Or.inl rfl⟩
  rintro a (h | h)
  · change a=wholeSurfacePenalty g n β at h
    rw [h]
    unfold wholeSurfacePenalty
    have hgR : (2:ℝ) ≤ g := by exact_mod_cast hg
    have he : 0 ≤ 2*(g:ℝ)-2+n := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact div_nonneg (mul_nonneg hβ (Nat.cast_nonneg _)) (mul_nonneg (by positivity) he)
  · obtain ⟨A,rfl⟩ := h
    exact div_nonneg (add_nonneg A.perimeter_nonneg (mul_nonneg hβ (Nat.cast_nonneg _))) A.area_pos.le

private theorem penalty_infimum_sublevel_subset (hg : 2 ≤ g) (hgn : g ≤ n)
    (β u : ℝ) (hu : 0 < u) (hβ : 12*Real.pi*u ≤ β) :
    {X : G.Moduli g n (fun _ => 0) | markedGeodesicPenaltyInfimum T β X ≤ u} ⊆
      hasCheapMarkedPenaltyCut T β (2*u) := by
  intro X hx
  have hp : 0 < Real.pi*u := mul_pos Real.pi_pos hu
  have hβpos : 0 ≤ β := by linarith only [hβ,hp]
  have ha : 0 < 2*(g:ℝ)-2+n := by
    have hgR : (2:ℝ) ≤ g := by exact_mod_cast hg
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hfull := whole_surface_penalty_lower g n hgn ha β hβpos
  have hL : 2*u ≤ wholeSurfacePenalty g n β := by
    change _ ≤ β*(n:ℝ)/(2*Real.pi*(2*(g:ℝ)-2+n))
    apply le_trans _ hfull
    apply (le_div_iff₀ (by positivity : 0 < 6*Real.pi)).mpr
    linarith only [hβ]
  let R := {wholeSurfacePenalty g n β} ∪ Set.range (fun A : MarkedPenaltyCut T X => A.ratio β)
  have hR : R.Nonempty := ⟨wholeSurfacePenalty g n β,Or.inl rfl⟩
  have hsub : sInf R < 2*u := lt_of_le_of_lt hx (by linarith)
  obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt hR hsub
  rcases ha with h|h
  · change a=wholeSurfacePenalty g n β at h
    rw [h] at ha'
    exact (not_lt_of_ge hL ha').elim
  · obtain ⟨A,rfl⟩ := h
    exact ⟨A,ha'.le⟩

/-- Complete WP upper bound of Appendix R.4 for H_β, with its original
infimum, whole-surface competitor and all actual proper competitors. -/
theorem actual_marked_geodesic_penalty_probability
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T) :
    ∃ C K u₀ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < u₀ ∧ ∃ g₀ : ℕ,
      ∀ g n : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n →
        ∀ β u : ℝ, 0 < u → u ≤ u₀ → 12*Real.pi*u ≤ β →
          wpProbability G g n {X | markedGeodesicPenaltyInfimum T β X ≤ u} ≤
            ENNReal.ofReal (C*((n:ℝ)^2/Real.sqrt (g:ℝ)*u^6+u^2/Real.sqrt (n:ℝ))) := by
  obtain ⟨C,K,u₀,hC,hK,hu₀,g₀,h⟩ := actual_cheap_marked_penalty_probability T RG MI
  refine ⟨64*C,K,u₀/2,by positivity,hK,by positivity,max 2 g₀,?_⟩
  intro g n hg hn β u hu hu' hβ
  have hg₂ : 2 ≤ g := (le_max_left _ _).trans hg
  have hgn : g ≤ n := by
    exact_mod_cast ((by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg g)).trans hn) : (g:ℝ) ≤ n)
  have h₂u : 0 < 2*u := by positivity
  have h₂u₀ : 2*u ≤ u₀ := by linarith
  have hp : 0 ≤ Real.pi*u := mul_nonneg Real.pi_pos.le hu.le
  have hβ' : 4*Real.pi*(2*u) ≤ β := by nlinarith only [hp,hβ]
  apply (measure_mono (penalty_infimum_sublevel_subset T hg₂ hgn β u hu hβ)).trans
  apply (h g n ((le_max_right _ _).trans hg) hn β (2*u) h₂u h₂u₀ hβ').trans
  apply ENNReal.ofReal_le_ofReal
  have hB : 0 ≤ u^2/Real.sqrt (n:ℝ) := by positivity
  calc
    _ = C*(64*((n:ℝ)^2/Real.sqrt (g:ℝ)*u^6)+4*(u^2/Real.sqrt (n:ℝ))) := by ring
    _ ≤ _ := by nlinarith only [mul_nonneg hC.le hB]

end WP.V5.DenseGeometry
