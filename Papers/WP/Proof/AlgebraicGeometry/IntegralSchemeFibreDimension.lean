import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.Maps.Basic

/-! Krull dimension of the original schemes under surjective integral morphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order

namespace WP.AlgebraicGeometry.CurveGenus

attribute [local instance] specializationOrder

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T0Space X] [T0Space Y]
variable {f : X → Y}

/-- On a closed continuous map, a specialization below an image lifts below the given point. -/
private theorem lt_lift_of_closedMap (hc : Continuous f) (hf : IsClosedMap f)
    {x : X} {y : Y} (hy : y < f x) : ∃ z, z < x ∧ f z = y := by
  have hSpec : f x ⤳ y := hy.le
  have hm : y ∈ closure ({f x} : Set Y) := specializes_iff_mem_closure.mp hSpec
  rw [← Set.image_singleton, hf.closure_image_eq_of_continuous hc] at hm
  obtain ⟨z,hz,rfl⟩ := hm
  have hz' : x ⤳ z := specializes_iff_mem_closure.mpr hz
  exact ⟨z, lt_of_le_not_ge hz' (fun hz₀ => hy.not_ge (Specializes.map hz₀ hc)), rfl⟩

private theorem exists_series_lift (hc : Continuous f) (hf : IsClosedMap f)
    (hs : Function.Surjective f) (p : LTSeries Y) :
    ∃ q : LTSeries X, q.length = p.length ∧ f q.head = p.head := by
  induction p using RelSeries.inductionOn with
  | singleton y =>
    obtain ⟨x,hx⟩ := hs y
    exact ⟨RelSeries.singleton _ x, rfl, hx⟩
  | cons p y hy ih =>
    obtain ⟨q,hq,hq'⟩ := ih
    have hy' : y < f q.head := hq'.symm ▸ hy
    obtain ⟨z,hz,hz'⟩ := lt_lift_of_closedMap hc hf hy'
    exact ⟨q.cons z hz, by simpa only [RelSeries.cons_length] using congrArg (· + 1) hq, by simpa⟩

/-- A closed continuous surjection cannot increase topological Krull dimension. -/
theorem topologicalKrullDim_le_of_closed_surjection [QuasiSober X] [QuasiSober Y]
    (hc : Continuous f) (hf : IsClosedMap f) (hs : Function.Surjective f) :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  unfold topologicalKrullDim
  rw [krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  apply iSup_le
  intro p
  obtain ⟨q,hq,_⟩ := exists_series_lift hc hf hs p
  rw [← hq]
  exact q.length_le_krullDim

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f]

private theorem integralFibre_t1Space (y : Y) : T1Space ↥(f.fiber y) := by
  let Z := f.fiber y
  let h := f.fiberToSpecResidueField y
  let : IsIntegralHom h := MorphismProperty.pullback_snd _ _ inferInstance
  let : IsAffine Z := inferInstance
  let k := CommRingCat.of (Y.residueField y)
  let e := Scheme.ΓSpecIso k
  let a := e.inv ≫ h.appTop
  have ha : a.hom.IsIntegral :=
    (RingHom.isIntegral_of_surjective e.inv.hom e.commRingCatIsoToRingEquiv.symm.surjective).trans
      _ _ (h.isIntegral_app ⊤ (isAffineOpen_top _))
  have hT : T1Space (PrimeSpectrum Γ(Z, ⊤)) := ⟨fun z => by
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal z).mpr
    let : (z.asIdeal.comap a.hom).IsPrime := Ideal.comap_isPrime a.hom z.asIdeal
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap a.hom ha z.asIdeal inferInstance⟩
  let : T1Space ↥(Spec Γ(Z, ⊤)) := hT
  exact Z.isoSpec.hom.homeomorph.symm.t1Space

attribute [local instance] specializationOrder

private theorem integralMap_strictMono : StrictMono f := by
  intro x z h
  have hSpec : z ⤳ x := h.le
  have hLe : f x ≤ f z := hSpec.map f.continuous
  refine lt_of_le_not_ge hLe ?_
  intro hGe
  have he : f z = f x := le_antisymm hGe hLe
  have hx : x ∈ Set.range (f.fiberι (f x)) :=
    f.range_fiberι (f x) ▸ (Set.mem_preimage.mpr (Set.mem_singleton _))
  have hz : z ∈ Set.range (f.fiberι (f x)) :=
    f.range_fiberι (f x) ▸ (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr he))
  obtain ⟨x',hx'⟩ := hx
  obtain ⟨z',hz'⟩ := hz
  let : T1Space ↥(f.fiber (f x)) := integralFibre_t1Space f (f x)
  have hzSpec : z' ⤳ x' := (f.fiberι (f x)).isEmbedding.toIsInducing.specializes_iff.mp
    (hz'.symm ▸ hx'.symm ▸ hSpec)
  have he' : z' = x' := hzSpec.eq
  exact h.ne (hx'.symm.trans (congrArg (f.fiberι (f x)) he'.symm) |>.trans hz')

/-- A surjective integral morphism preserves the actual Krull dimension. -/
theorem topologicalKrullDim_eq_of_integral_surjective [Surjective f] :
    topologicalKrullDim X = topologicalKrullDim Y := by
  refine le_antisymm ?_
    (topologicalKrullDim_le_of_closed_surjection f.continuous f.isClosedMap f.surjective)
  unfold topologicalKrullDim
  rw [krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  exact krullDim_le_of_strictMono f (integralMap_strictMono f)

end WP.AlgebraicGeometry.CurveGenus
