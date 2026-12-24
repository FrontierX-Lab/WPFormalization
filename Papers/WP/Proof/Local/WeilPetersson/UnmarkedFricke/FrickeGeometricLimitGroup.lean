import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.LocalUniformFrickeDiscreteness
import Papers.WP.Proof.Local.T0.PSLCyclicCentralizer
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Evaluated original deck words which converge along one fixed filter
form an actual discrete torsion-free PSL group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology MeasureTheory
open scoped MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP

/-- Values attained as limits of genuine words along the same varying
representation family form a subgroup of the original PSL group. -/
def frickeFamilyGeometricLimitSubgroup {R : CofiniteSurfaceGroup} {I : Type*}
    (l : Filter I) (r : I → Representation R) : Subgroup PSL2 where
  carrier := {g | ∃ w : I → Deck R.val, Tendsto (fun i => (r i).hom (w i)) l (𝓝 g)}
  one_mem' := by
    refine ⟨fun _ => 1,?_⟩
    simpa only [map_one] using (tendsto_const_nhds : Tendsto (fun _ : I => (1 : PSL2)) l (𝓝 1))
  mul_mem' := by
    rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨fun i => a i * b i,by simpa only [map_mul] using ha.mul hb⟩
  inv_mem' := by
    rintro _ ⟨a,ha⟩
    exact ⟨fun i => (a i)⁻¹,by simpa only [map_inv] using ha.inv⟩

section

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
variable {X : Type*} [TopologicalSpace X] {L : X → Fin n → ℝ}
variable (r : ∀ x, MarkedRepresentation P (L x)) (hr : Continuous (fun x => (r x).val))
variable {I : Type*} (l : Filter I) (x : I → X) (x₀ : X) (hx : Tendsto x l (𝓝 x₀))

include hr hx in
/-- All original limiting holonomies belong to the geometric limit of a
continuous marked Fricke family. -/
theorem fricke_family_range_le_geometric_limit :
    (r x₀).val.hom.range ≤ frickeFamilyGeometricLimitSubgroup l (fun i => (r (x i)).val) := by
  rintro _ ⟨w,rfl⟩
  have hC : Continuous (fun y : X => (r y).val.hom w) :=
    (continuous_representation_evaluation R w).comp hr
  exact ⟨fun _ => w,hC.continuousAt.tendsto.comp hx⟩

include hx in
private theorem fricke_family_limit_word_eventually_one [l.NeBot]
    (w : I → Deck R.val) (g : PSL2)
    (hW : Tendsto (fun i => (r (x i)).val.hom (w i)) l (𝓝 g))
    (V : Set PSL2) (hV : V ∈ 𝓝 g) (U : Set X) (hU : U ∈ 𝓝 x₀)
    (hUV : ∀ y ∈ U, ∀ a : Deck R.val, (r y).val.hom a ∈ V → a = 1) :
    ∀ᶠ i in l, w i = 1 := by
  filter_upwards [hx.eventually hU,hW.eventually hV] with i hi hw
  exact hUV (x i) hi (w i) hw

include hr hx in
/-- The geometric limit subgroup is discrete and torsion-free by the
same uniform actual identity neighborhood and the original deck words. -/
theorem fricke_family_geometric_limit_is_discrete_torsionFree [l.NeBot] :
    let H := frickeFamilyGeometricLimitSubgroup l (fun i => (r (x i)).val)
    DiscreteTopology H ∧ TorsionFree H := by
  let H := frickeFamilyGeometricLimitSubgroup l (fun i => (r (x i)).val)
  obtain ⟨U,hU,V,hV,hUV⟩ := actual_fricke_family_locally_uniformly_discrete r hr x₀
  obtain ⟨W,hWV,hOpen,hOne⟩ := mem_nhds_iff.mp hV
  have hOnly (g : H) (hg : g.val ∈ W) : g = 1 := by
    obtain ⟨w,hw⟩ := g.property
    have he := fricke_family_limit_word_eventually_one r l x x₀ hx w g.val hw W (hOpen.mem_nhds hg) U hU
      (fun r hr a ha => hUV r hr a (hWV ha))
    have hAt : Tendsto (fun i => (r (x i)).val.hom (w i)) l (𝓝 1) :=
      tendsto_const_nhds.congr' (he.mono fun i hi => by
        change (1 : PSL2) = (r (x i)).val.hom (w i)
        rw [hi,map_one])
    exact Subtype.ext (tendsto_nhds_unique hw hAt)
  have hOpenOne : IsOpen ({1} : Set H) := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    rw [mem_singleton_iff.mp hg]
    have hW₁ : W ∈ 𝓝 ((1 : H) : PSL2) := hOpen.mem_nhds hOne
    exact ((continuous_subtype_val : Continuous (Subtype.val : H → PSL2)).continuousAt.eventually hW₁).mono
      fun x h => mem_singleton_iff.mpr (hOnly x h)
  refine ⟨discreteTopology_of_isOpen_singleton_one hOpenOne,?_⟩
  intro g k hk hg
  obtain ⟨w,hw⟩ := g.property
  have hgP : g.val ^ k = 1 := congrArg (fun t : H => t.val) hg
  have hP : Tendsto (fun i => (r (x i)).val.hom (w i ^ k)) l (𝓝 1) := by
    simpa only [map_pow,hgP] using hw.pow k
  have hPower := fricke_family_limit_word_eventually_one r l x x₀ hx (fun i => w i ^ k)
    1 hP V hV U hU hUV
  have hAt : Tendsto (fun i => (r (x i)).val.hom (w i)) l (𝓝 1) :=
    tendsto_const_nhds.congr' (hPower.mono fun i hi => by
      change (1 : PSL2) = (r (x i)).val.hom (w i)
      rw [R.val.property.2 (w i) k hk hi,map_one])
  exact Subtype.ext (tendsto_nhds_unique hw hAt)

include hr hx in
/-- Package the geometric limit of the continuous original family as a
literal discrete torsion-free PSL surface group. -/
def frickeFamilyGeometricLimitSurface [l.NeBot] : SurfaceGroup := by
  let H := frickeFamilyGeometricLimitSubgroup l (fun i => (r (x i)).val)
  have h := fricke_family_geometric_limit_is_discrete_torsionFree r hr l x x₀ hx
  let : DiscreteTopology H := h.1
  exact ⟨⟨⟨H,Subgroup.isClosed_of_discreteTopology⟩⟩,h.1,h.2⟩

end

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
variable {I : Type*} (l : Filter I) (ρ : I → MarkedRepresentation P L)

/-- Values attained as limits of genuine words along the same varying
representation family form a subgroup of the original PSL group. -/
def frickeGeometricLimitSubgroup : Subgroup PSL2 :=
  frickeFamilyGeometricLimitSubgroup l (fun i => (ρ i).val)

/-- All words of the limiting marked representation belong to the original
geometric limit subgroup whenever the representations converge. -/
theorem fricke_range_le_geometric_limit (ρ₀ : MarkedRepresentation P L)
    (hρ : Tendsto ρ l (𝓝 ρ₀)) :
    ρ₀.val.hom.range ≤ frickeGeometricLimitSubgroup l ρ :=
  fricke_family_range_le_geometric_limit (L := fun _ : MarkedRepresentation P L => L)
    id continuous_subtype_val l ρ ρ₀ hρ

/-- The geometric limit subgroup is discrete and torsion-free by the
same uniform actual identity neighborhood and the original deck words. -/
theorem fricke_geometric_limit_is_discrete_torsionFree [l.NeBot] (ρ₀ : MarkedRepresentation P L)
    (hρ : Tendsto ρ l (𝓝 ρ₀)) :
    DiscreteTopology (frickeGeometricLimitSubgroup l ρ) ∧ TorsionFree (frickeGeometricLimitSubgroup l ρ) :=
  fricke_family_geometric_limit_is_discrete_torsionFree (L := fun _ : MarkedRepresentation P L => L)
    id continuous_subtype_val l ρ ρ₀ hρ

/-- The same geometric group packaged as an actual surface group. -/
def frickeGeometricLimitSurface [l.NeBot] (ρ₀ : MarkedRepresentation P L)
    (hρ : Tendsto ρ l (𝓝 ρ₀)) : SurfaceGroup :=
  frickeFamilyGeometricLimitSurface (L := fun _ : MarkedRepresentation P L => L)
    id continuous_subtype_val l ρ ρ₀ hρ

end WP.V5.Local.BorderedSource
