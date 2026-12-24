import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPUnmarkedLocalDensity
import Mathlib.Topology.Compactness.Lindelof

/-! Exact finite-chart masses patch over the whole open strict shape in
the original source measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory

namespace WP.V5.Brownian.BC.FiniteForestGeometry

/-- Local equality on all points of a second countable chart patches
the exact pushforward restriction to the entire measurable image. -/
theorem actual_finite_wp_map_restrict_of_open_local_density {X Y : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) (V : Set X)
    (f : X → Y) (hf : Measurable f) (hi : InjOn f V)
    (hImage : MeasurableSet (f '' V))
    (hLocal : ∀ z ∈ V, ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ V ∧
      MeasurableSet (f '' O) ∧ (μ.restrict O).map f = ν.restrict (f '' O)) :
    (μ.restrict V).map f = ν.restrict (f '' V) := by
  classical
  have hZ (z : V) := hLocal z.val z.property
  choose O hO hPoint hSub hImg hν using hZ
  have hCover : V ⊆ ⋃ z, O z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hPoint ⟨z,hz⟩⟩
  obtain ⟨v,hv,hVC⟩ := (HereditarilyLindelofSpace.isLindelof V).elim_countable_subcover O hO hCover
  have hImageCover : f '' V = ⋃ z ∈ v, f '' O z := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,hz,hxO⟩ := mem_iUnion₂.mp (hVC hx)
      exact mem_iUnion₂.mpr ⟨z,hz,x,hxO,rfl⟩
    · intro h
      obtain ⟨z,_,x,hxz,hex⟩ := mem_iUnion₂.mp h
      exact ⟨x,hSub z hxz,hex⟩
  let μ' := (μ.restrict V).map f
  have hLocal' (z : V) : μ'.restrict (f '' O z) = ν.restrict (f '' O z) := by
    have hInv : f ⁻¹' (f '' O z) ∩ V = O z := by
      ext x
      constructor
      · rintro ⟨⟨y,hy,he⟩,hx⟩
        exact hi (hSub z hy) hx he ▸ hy
      · exact fun hx => ⟨⟨x,hx,rfl⟩,hSub z hx⟩
    dsimp only [μ']
    rw [Measure.restrict_map hf (hImg z),Measure.restrict_restrict (hf (hImg z)),hInv]
    exact hν z
  have hAll : μ'.restrict (f '' V) = ν.restrict (f '' V) := by
    rw [hImageCover]
    exact (Measure.restrict_biUnion_congr hv).2 (fun i _ => hLocal' i)
  have hFull : μ'.restrict (f '' V) = μ' := by
    have hSub' : V ⊆ f ⁻¹' (f '' V) := fun z hz => ⟨z,hz,rfl⟩
    dsimp only [μ']
    rw [Measure.restrict_map hf hImage,Measure.restrict_restrict (hf hImage),
      inter_eq_right.mpr hSub']
  exact hFull.symm.trans hAll

end WP.V5.Brownian.BC.FiniteForestGeometry
