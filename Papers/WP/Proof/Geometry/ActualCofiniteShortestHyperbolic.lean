import Papers.WP.Proof.Geometry.ActualClosedSystole
import Papers.WP.Proof.Geometry.ActualUnitCuspFirstContact

/-! The actual cofinite hyperbolic spectrum selects a minimal primitive
once a short hyperbolic deck element exists. A self-intersection can only
cut that shortest geodesic into two parabolic pieces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.ActualSurface

open WP.External.HyperbolicPacking
open Axial Axial.Classification Axial.AxisClassification Axial.PrimitiveRoots PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A bounded genuine hyperbolic word supplies the minimum of the literal
cofinite primitive length spectrum, with the same physical bound. -/
theorem exists_actual_shortest_hyperbolic_primitive
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (R : ℝ) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (hR : translationLength γ ≤ R) :
    ∃ u : PrimitiveAxis (DeckGroup Γ) univ, u.period ≤ R ∧
      ∀ δ : Γ, 2 < |Matrix.trace (δ : SL(2, ℝ)).val| → u.period ≤ translationLength δ := by
  have step (η : Γ) (hη : 2 < |Matrix.trace (η : SL(2, ℝ)).val|) :
      ∃ v : PrimitiveAxis (DeckGroup Γ) univ, v.period ≤ translationLength η := by
    obtain ⟨δ,k,hk,hP,hH,_,hLen⟩ := exists_primitive_root Γ η hη
    let v := primitiveAxis Γ δ hH hP
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨v,hLen.symm ▸ le_mul_of_one_le_left (translationLength_pos δ hH).le hk'⟩
  obtain ⟨u₀,hu₀⟩ := step γ hγ
  let K := shortClassesOfFiniteArea Γ hf R
  let d := Classes.classOf Γ u₀
  have hd : d ∈ K :=
    (mem_shortClassesOfFiniteArea Γ hf R d).mpr ((Classes.period_class Γ u₀).trans_le
      (hu₀.trans hR))
  obtain ⟨c,_,hMin⟩ := Finset.exists_min_image K (Classes.length Γ) ⟨d,hd⟩
  let u := Classes.representative Γ c
  have hu : u.period ≤ R := (hMin d hd).trans ((Classes.period_class Γ u₀).trans_le
    (hu₀.trans hR))
  refine ⟨u,hu,?_⟩
  intro δ hδ
  by_cases h : R ≤ translationLength δ
  · exact hu.trans h
  · obtain ⟨v,hv⟩ := step δ hδ
    let w := Classes.classOf Γ v
    have hW := (Classes.period_class Γ v).trans_le hv
    have hw : w ∈ K := (mem_shortClassesOfFiniteArea Γ hf R w).mpr
      (hW.trans (le_of_not_ge h))
    exact (hMin w hw).trans hW

omit [DiscreteTopology ↥Γ] in
/-- At any genuine crossing of an actual shortest hyperbolic primitive
both oriented subarcs have nontrivial nonhyperbolic return words. Their
product is literally the original oriented deck period. -/
theorem shortest_hyperbolic_actual_crossing_splits
    (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hMin : ∀ δ : Γ, 2 < |Matrix.trace (δ : SL(2, ℝ)).val| →
      u.period ≤ translationLength δ)
    (s t : ℝ) (hs : s ∈ Ico 0 u.period) (ht : t ∈ Ico 0 u.period) (hst : s < t)
    (he : OrbitSurface.projection Γ (u.axis s) = OrbitSurface.projection Γ (u.axis t)) :
    ∃ γ η : Γ, γ ≠ 1 ∧ η ≠ 1 ∧
      γ • u.axis s = u.axis t ∧ η • u.axis t = u.axis (s+u.period) ∧
      η*γ = (deckEquiv Γ).symm u.deck ∧
      |Matrix.trace (γ : SL(2, ℝ)).val| ≤ 2 ∧
      |Matrix.trace (η : SL(2, ℝ)).val| ≤ 2 := by
  let δ := (deckEquiv Γ).symm u.deck
  obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
  let η := δ*γ⁻¹
  have hStep : δ • u.axis s = u.axis (s+u.period) := by
    have h := u.translates s
    rw [← (deckEquiv Γ).apply_symm_apply u.deck,deckEquiv_apply] at h
    exact h
  have hη : η • u.axis t = u.axis (s+u.period) := by
    rw [← hγ,show η = δ*γ⁻¹ from rfl,mul_smul,inv_smul_smul]
    exact hStep
  have hDist (k : Γ) (a b : ℝ) (h : k • u.axis a = u.axis b) :
      translationLength k ≤ |a-b| := by
    have h' := translationLength_le_displacement k (u.axis a)
    change (k : SL(2, ℝ)) • u.axis a = u.axis b at h
    rwa [h,u.isometry.dist_eq,Real.dist_eq] at h'
  refine ⟨γ,η,?_,?_,hγ,hη,by change (δ*γ⁻¹)*γ = δ; group,?_,?_⟩
  · intro h
    have he' : u.axis s = u.axis t := by simpa only [h,one_smul] using hγ
    exact hst.ne (u.isometry.injective he')
  · intro h
    have he' : u.axis t = u.axis (s+u.period) := by simpa only [h,one_smul] using hη
    have he'' := u.isometry.injective he'
    linarith only [he'',ht.2,hs.1]
  · by_contra! h
    have hγD := hDist γ s t hγ
    rw [abs_of_nonpos (sub_nonpos.mpr hst.le)] at hγD
    linarith only [hMin γ h,hγD,ht.2,hs.1]
  · by_contra! h
    have hηD := hDist η t (s+u.period) hη
    rw [abs_of_nonpos (by linarith only [ht.2,hs.1])] at hηD
    linarith only [hMin η h,hηD,hst]

/-- The original finite-area quotient with a unit cusp has an actual
shortest hyperbolic primitive bounded by its original physical area. -/
theorem exists_actual_unit_cusp_shortest_primitive
    (P : Γ) (hP : P ∈ primitiveParabolics Γ)
    (hUnit : (P : SL(2, ℝ)) = unipotent 1 ∨ (P : SL(2, ℝ)) = -unipotent 1)
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ u : PrimitiveAxis (DeckGroup Γ) univ,
      u.period ≤ 2 * Real.arcosh (1 + (OrbitSurface.area Γ univ).toReal) ∧
      ∀ δ : Γ, 2 < |Matrix.trace (δ : SL(2, ℝ)).val| → u.period ≤ translationLength δ := by
  obtain ⟨γ,hγ,hBound⟩ := actual_unit_cusp_exists_area_bounded_hyperbolic_word Γ P hP hUnit hFinite
  exact exists_actual_shortest_hyperbolic_primitive Γ hFinite _ γ hγ hBound

end WP.Geometry.HyperbolicModel.ActualSurface
