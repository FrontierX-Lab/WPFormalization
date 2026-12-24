import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.AreaTransport

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.IsometricTransplant
open Set MeasureTheory
open WP.V5.Stage1.LocalTrialTransport
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [T2Space X] [T2Space Y] {U : Set X} {V : Set Y}

/-- Literal geometric image of a source annulus under the supplied actual
open-set isometry/homeomorphism. No spectral quantity is included. -/
def transportedSet (e : U ≃ₜ V) (A : Set X) : Set Y :=
  Subtype.val '' (e '' (Subtype.val ⁻¹' A))

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [T2Space X] [T2Space Y] in
theorem transportedSet_subset (e : U ≃ₜ V) (A : Set X) : transportedSet e A ⊆ V := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [T2Space X] [T2Space Y] in
theorem mem_transportedSet (e : U ≃ₜ V) (A : Set X) (y : V) :
    y.val∈transportedSet e A ↔ (e.symm y).val∈A := by
  constructor
  · rintro ⟨v,⟨x,hx,rfl⟩,hy⟩
    have hxy : e x=y := Subtype.ext hy
    change x.val∈A at hx
    simpa only [←hxy,Homeomorph.symm_apply_apply] using hx
  · intro hx
    exact ⟨y,⟨e.symm y,hx,e.apply_symm_apply y⟩,rfl⟩

omit [T2Space X] [T2Space Y] in
theorem transportedSet_measurable (_hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (A : Set X) (hA : MeasurableSet A) : MeasurableSet (transportedSet e A) := by
  apply (MeasurableEmbedding.subtype_coe hV.measurableSet).measurableSet_image.mpr
  apply e.measurableEmbedding.measurableSet_image.mpr
  exact hA.preimage measurable_subtype_coe

omit [T2Space X] [T2Space Y] [TopologicalSpace X] [BorelSpace X] in
theorem subtype_comap_measure (μ : Measure X) (hU : MeasurableSet U)
    (A : Set X) (hA : MeasurableSet A) (hAU : A ⊆ U) :
    (μ.comap (Subtype.val : U → X)) (Subtype.val ⁻¹' A)=μ A := by
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs => (MeasurableEmbedding.subtype_coe hU).measurableSet_image.mpr hs)
    μ (hA.preimage measurable_subtype_coe)]
  congr 1
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩;exact hv
  · intro hx;exact ⟨⟨x,hAU hx⟩,hx,rfl⟩

omit [T2Space X] [T2Space Y] in
theorem transportedSet_measure (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (μ : Measure X) (ν : Measure Y)
    (hMP : MeasurePreserving e (μ.comap Subtype.val) (ν.comap Subtype.val))
    (A : Set X) (hA : MeasurableSet A) (hAU : A ⊆ U) : ν (transportedSet e A)=μ A := by
  have hB : MeasurableSet (e '' (Subtype.val ⁻¹' A)) :=
    e.measurableEmbedding.measurableSet_image.mpr (hA.preimage measurable_subtype_coe)
  have hm := hMP.measure_preimage_emb e.measurableEmbedding (e '' (Subtype.val ⁻¹' A))
  rw [e.injective.preimage_image] at hm
  rw [subtype_comap_measure μ hU.measurableSet A hA hAU] at hm
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs => (MeasurableEmbedding.subtype_coe hV.measurableSet).measurableSet_image.mpr hs) ν hB] at hm
  exact hm.symm

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [T2Space X] [T2Space Y] in
theorem transport_indicator (e : U ≃ₜ V) (A : Set X) (u : X → ℂ) :
    transport e (fun x : U => A.indicator u x.val)=
      (transportedSet e A).indicator (transport e (fun x : U => u x.val)) := by
  classical
  funext y
  by_cases hy : y∈V
  · change transport e (fun x : U => A.indicator u x.val) (⟨y,hy⟩ : V).val=_
    rw [transport_on]
    by_cases ha : (e.symm ⟨y,hy⟩).val∈A
    · rw [indicator_of_mem ha,indicator_of_mem ((mem_transportedSet e A ⟨y,hy⟩).mpr ha),transport_on]
    · rw [indicator_of_notMem ha,indicator_of_notMem (mt ((mem_transportedSet e A ⟨y,hy⟩).mp) ha)]
  · rw [transport_off e _ hy,indicator_of_notMem (fun h => hy (transportedSet_subset e A h))]

theorem setIntegral_transport (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (μ : Measure X) (ν : Measure Y)
    (hMP : MeasurePreserving e (μ.comap Subtype.val) (ν.comap Subtype.val))
    (A : Set X) (hA : MeasurableSet A) (hAU : A ⊆ U) (u : X → ℂ) :
    (∫ y in transportedSet e A,transport e (fun x : U => u x.val) y ∂ν)=∫ x in A,u x ∂μ := by
  rw [←integral_indicator (transportedSet_measurable hU hV e A hA),←transport_indicator]
  have he := integral_zero_extended_transport hU hV e μ ν hMP (A.indicator u)
    (fun x hx => indicator_of_notMem (fun h => hx (hAU h)) u) id rfl
  simpa only [id_eq,integral_indicator hA] using he

end WP.V5.Stage1.IsometricTransplant
