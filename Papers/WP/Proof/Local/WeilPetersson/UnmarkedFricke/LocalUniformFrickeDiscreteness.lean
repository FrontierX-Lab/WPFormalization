import Papers.WP.Proof.Local.WeilPetersson.RawFricke.RepresentationTopology
import Papers.WP.Proof.Local.T0.PSLMargulis
import Papers.WP.Proof.Local.T0.PSLCyclicCentralizer
import Papers.WP.Proof.Geometry.CofiniteDeckNoncyclic
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! A common identity neighborhood excludes all nontrivial evaluated deck
words in the original fixed-boundary Fricke representation family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Metric
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.RootedHolonomy

private theorem free_discrete_three_small_movers_eq_one
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a b c : PSL2) (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ)
    (hNoncommute : ¬ Commute a b) (z : ℍ)
    (h0 : dist z (c • z) < 1 / 2)
    (h1 : dist z ((a * c * a⁻¹) • z) < 1 / 2)
    (h2 : dist z ((b * c * b⁻¹) • z) < 1 / 2) : c = 1 := by
  by_contra hn
  have hCom (u : PSL2) (hu : u ∈ Γ) (h : dist z ((u * c * u⁻¹) • z) < 1 / 2) : Commute c u :=
    PositiveFrame.commute_of_commute_conjugate Γ c u hc hn hu
      (commute_of_small_psl_displacement Γ c (u * c * u⁻¹) hc
        (Γ.mul_mem (Γ.mul_mem hu hc) (Γ.inv_mem hu)) z h0 h)
  obtain ⟨d,_,_,hCent⟩ := PositiveFrame.exists_cyclic_centralizer Γ c hc hn
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp ((hCent a ha).mp (hCom a ha h1))
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp ((hCent b hb).mp (hCom b hb h2))
  apply hNoncommute
  rw [← hm,← hn]
  exact (Commute.refl d).zpow_zpow m n

private theorem original_finite_area_deck_has_noncommuting_pair (R : CofiniteSurfaceGroup) :
    ∃ a b : Deck R.val, ¬ Commute a b := by
  let Γ := Deck R.val
  have hNC : ¬ IsCyclic Γ := deck_not_isCyclic_of_finite_area R.val R.property.2
  let : Nontrivial Γ := by
    by_contra hN
    let : Subsingleton Γ := not_nontrivial_iff_subsingleton.mp hN
    exact hNC inferInstance
  let : DiscreteTopology Γ := R.val.property.1
  let : IsCancelSMul Γ ℍ := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree Γ R.val.property.2
  by_contra! hAll
  obtain ⟨c,hc⟩ := exists_ne (1 : Γ)
  have hc' : (c : PSL2) ≠ 1 := fun h => hc (Subtype.ext h)
  obtain ⟨d,_,_,hCent⟩ := PositiveFrame.exists_cyclic_centralizer Γ c.val c.property hc'
  let f : Γ →* Subgroup.zpowers d :=
    { toFun := fun a => ⟨a.val,(hCent a.val a.property).mp ((hAll c a).map Γ.subtype)⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun g : Subgroup.zpowers d => (g : PSL2)) h
  exact hNC (isCyclic_of_injective f hf)

/-- A continuous family of actual Fricke holonomies, including variable
peripheral lengths, has a common identity neighborhood near each point. -/
theorem actual_fricke_family_locally_uniformly_discrete
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {X : Type*} [TopologicalSpace X] {L : X → Fin n → ℝ}
    (ρ : ∀ x, MarkedRepresentation P (L x)) (hρ : Continuous (fun x => (ρ x).val)) (x₀ : X) :
    ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 (1 : PSL2),
      ∀ x ∈ U, ∀ w : Deck R.val, (ρ x).val.hom w ∈ V → w = 1 := by
  obtain ⟨a,b,hAB⟩ := original_finite_area_deck_has_noncommuting_pair R
  let T := X × PSL2
  let F (w : Deck R.val) (p : T) := (ρ p.1).val.hom w * p.2 * ((ρ p.1).val.hom w)⁻¹
  have hF (w : Deck R.val) : Continuous (F w) := by
    have h : Continuous (fun p : T => (ρ p.1).val.hom w) :=
      (continuous_representation_evaluation R w).comp (hρ.comp continuous_fst)
    exact (h.mul continuous_snd).mul h.inv
  let z : ℍ := UpperHalfPlane.I
  have hSmall (f : T → PSL2) (hf : Continuous f) (hOne : f (x₀,1) = 1) :
      {p : T | dist z (f p • z) < (1/2 : ℝ)} ∈ 𝓝 (x₀,1) := by
    have h : Continuous (fun p : T => dist z (f p • z)) :=
      continuous_const.dist (hf.smul continuous_const)
    have hBase : dist z (f (x₀,1) • z) < (1/2 : ℝ) := by
      rw [hOne,one_smul,dist_self]
      norm_num
    exact h.continuousAt.eventually (Iio_mem_nhds hBase)
  have hNear : {p : T | dist z (p.2 • z) < (1/2 : ℝ) ∧ dist z (F a p • z) < 1/2 ∧
      dist z (F b p • z) < 1/2} ∈ 𝓝 (x₀,1) := by
    exact Filter.inter_mem (hSmall Prod.snd continuous_snd rfl)
      (Filter.inter_mem (hSmall (F a) (hF a) (by simp [F])) (hSmall (F b) (hF b) (by simp [F])))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hNear
  refine ⟨U,hU,V,hV,?_⟩
  intro x hx w hw
  let r := ρ x
  let Γ := r.val.hom.range
  let : DiscreteTopology Γ := r.property.discrete
  let : IsCancelSMul Γ ℍ := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree Γ r.property.torsionFree
  have hNot : ¬ Commute (r.val.hom a) (r.val.hom b) := by
    intro h
    apply hAB
    apply r.property.faithful
    simpa only [map_mul] using h.eq
  have hMoves := hUV (show (x,r.val.hom w) ∈ U ×ˢ V from ⟨hx,hw⟩)
  have hOne := free_discrete_three_small_movers_eq_one Γ (r.val.hom a) (r.val.hom b) (r.val.hom w)
    ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨w,rfl⟩ hNot z hMoves.1 hMoves.2.1 hMoves.2.2
  apply r.property.faithful
  simpa only [map_one] using hOne

/-- At each actual fixed-boundary Fricke representation there are
neighborhoods uniform in every original deck word: only the identity
word may evaluate inside the selected identity neighborhood. -/
theorem actual_fixed_length_fricke_locally_uniformly_discrete
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (ρ₀ : MarkedRepresentation P L) :
    ∃ U ∈ 𝓝 ρ₀, ∃ V ∈ 𝓝 (1 : PSL2),
      ∀ ρ ∈ U, ∀ w : Deck R.val, ρ.val.hom w ∈ V → w = 1 :=
  actual_fricke_family_locally_uniformly_discrete (L := fun _ : MarkedRepresentation P L => L)
    id continuous_subtype_val ρ₀

/-- Original words stabilize also along a variable-length Fricke family. -/
theorem eventually_fricke_family_word_eq_of_convergent_value
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {X : Type*} [TopologicalSpace X] {L : X → Fin n → ℝ} (ρ : ∀ x, MarkedRepresentation P (L x))
    (hρ : Continuous (fun x => (ρ x).val)) {I : Type*} {l : Filter I}
    (x₀ : X) (x : I → X) (w : I → Deck R.val) (w₀ : Deck R.val)
    (hx : Tendsto x l (𝓝 x₀))
    (hW : Tendsto (fun i => (ρ (x i)).val.hom (w i)) l (𝓝 ((ρ x₀).val.hom w₀))) :
    ∀ᶠ i in l, w i = w₀ := by
  obtain ⟨U,hU,V,hV,hUV⟩ := actual_fricke_family_locally_uniformly_discrete ρ hρ x₀
  have hCont : Continuous (fun x : X => (ρ x).val.hom w₀) :=
    (continuous_representation_evaluation R w₀).comp hρ
  have hFixed : Tendsto (fun i => (ρ (x i)).val.hom w₀) l (𝓝 ((ρ x₀).val.hom w₀)) :=
    hCont.continuousAt.tendsto.comp hx
  have hRelative : Tendsto (fun i => (ρ (x i)).val.hom (w i * w₀⁻¹)) l (𝓝 1) := by
    simpa only [map_mul,map_inv,mul_inv_cancel] using hW.mul hFixed.inv
  filter_upwards [hx.eventually hU,hRelative.eventually hV] with i hi hw
  exact mul_inv_eq_one.mp (hUV (x i) hi (w i * w₀⁻¹) hw)

/-- When moving original deck words converge to the value of a fixed
original word at the limiting Fricke representation, the words stabilize. -/
theorem eventually_fricke_word_eq_of_convergent_value
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    {I : Type*} {l : Filter I} (ρ₀ : MarkedRepresentation P L)
    (ρ : I → MarkedRepresentation P L) (w : I → Deck R.val) (w₀ : Deck R.val)
    (hρ : Tendsto ρ l (𝓝 ρ₀))
    (hW : Tendsto (fun i => (ρ i).val.hom (w i)) l (𝓝 (ρ₀.val.hom w₀))) :
    ∀ᶠ i in l, w i = w₀ :=
  eventually_fricke_family_word_eq_of_convergent_value (L := fun _ : MarkedRepresentation P L => L)
    id continuous_subtype_val ρ₀ ρ w w₀ hρ hW

end WP.V5.Local.BorderedSource
