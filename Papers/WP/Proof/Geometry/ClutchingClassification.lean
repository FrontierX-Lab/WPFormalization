import Papers.WP.Proof.Geometry.ClutchingIntegerModels
import Papers.WP.Proof.Geometry.ClutchingNecessityWinding
import Papers.WP.Proof.Geometry.ClutchingHyperplaneMarked

noncomputable section
namespace WP.Geometry.ComplexClutching
open ProjectiveNodal ProjectiveLineBundle WP.CircleLift Set Topology Bundle

/-- Actual isomorphism of the constructed bundles: a homeomorphism of the original total
spaces which on every original fiber is a complex-linear equivalence. -/
def ClutchingIsomorphic (f g : C(Circle,ℂ)) (hf : ∀ z,f z≠0) (hg : ∀ z,g z≠0) : Prop :=
  ∃ e : ClutchingTotal f hf ≃ₜ ClutchingTotal g hg,
    ∃ Φ : ∀ b,ClutchingFiber f hf b ≃L[ℂ] ClutchingFiber g hg b,
      ∀ b v,e ⟨b,v⟩=⟨b,Φ b v⟩

/-- Classification within this genuine clutching family, in both directions. -/
theorem clutching_isomorphic_iff (f g : C(Circle,ℂ)) (hf : ∀ z,f z≠0) (hg : ∀ z,g z≠0) :
    ClutchingIsomorphic f g hf hg ↔
      winding (normalizedLoop (phaseMap f hf))=winding (normalizedLoop (phaseMap g hg)) := by
  constructor
  · rintro ⟨e,Φ,he⟩
    exact Necessity.clutching_homeomorph_winding_eq f g hf hg Φ e he
  · exact exists_clutching_bundle_homeomorph_of_winding_eq f g hf hg

theorem integer_clutching_isomorphic_iff (n m : ℤ) :
    ClutchingIsomorphic (signedPowerBoundary n) (signedPowerBoundary m)
      (signedPowerBoundary_ne_zero n) (signedPowerBoundary_ne_zero m) ↔ n=m := by
  rw [clutching_isomorphic_iff,winding_signedPowerBoundary,winding_signedPowerBoundary]

theorem clutching_integer_normal_form_unique (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0) (n : ℤ) :
    ClutchingIsomorphic f (signedPowerBoundary n) hf (signedPowerBoundary_ne_zero n) ↔
      winding (normalizedLoop (phaseMap f hf))=n := by
  rw [clutching_isomorphic_iff,winding_signedPowerBoundary]

theorem winding_identityBoundary :
    winding (normalizedLoop (phaseMap identityBoundary identityBoundary_ne_zero))=1 := by
  have he : phaseMap identityBoundary identityBoundary_ne_zero=ContinuousMap.id Circle := by
    apply DFunLike.ext
    intro z
    exact phase_of_circle z
  rw [he,winding_normalizedLoop_id]

/-- The class of the original tautological dual O(1), with its original Hom-bundle topology,
is identified by its actual clutching map, rather than by assigning it a degree. -/
theorem clutching_hyperplane_iff (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0) :
    (∃ e : ClutchingTotal f hf ≃ₜ HyperplaneTotal,
      ∃ Φ : ∀ b,ClutchingFiber f hf b ≃L[ℂ] HyperplaneFiber b,
        ∀ b v,e ⟨b,v⟩=⟨b,Φ b v⟩) ↔
      winding (normalizedLoop (phaseMap f hf))=1 := by
  constructor
  · rintro ⟨e,Φ,he⟩
    have hh : ClutchingIsomorphic f identityBoundary hf identityBoundary_ne_zero := by
      refine ⟨e.trans clutchingHyperplaneHomeomorph.symm,
        fun b=>(Φ b).trans (clutchingHyperplaneFiberEquiv b).symm,?_⟩
      intro b v
      change clutchingHyperplaneHomeomorph.symm (e ⟨b,v⟩)=_
      rw [he]
      exact clutchingHyperplaneHomeomorph_symm_fiber b (Φ b v)
    exact ((clutching_isomorphic_iff _ _ hf _).mp hh).trans winding_identityBoundary
  · intro hw
    obtain ⟨e,Φ,he⟩ := (clutching_isomorphic_iff f identityBoundary hf identityBoundary_ne_zero).mpr
      (hw.trans winding_identityBoundary.symm)
    refine ⟨e.trans clutchingHyperplaneHomeomorph,
      fun b=>(Φ b).trans (clutchingHyperplaneFiberEquiv b),?_⟩
    intro b v
    change clutchingHyperplaneHomeomorph (e ⟨b,v⟩)=_
    rw [he]
    exact clutchingHyperplaneHomeomorph_fiber b (Φ b v)

/-- All four actual marked relative cotangent bundles in the original stable four-point
family occupy this same topological class. No claim about general DM spaces is made. -/
theorem clutching_marked_cotangent_iff (a : Fin 4) (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0) :
    (∃ e : ClutchingTotal f hf ≃ₜ MarkedCotangentTotal a,
      ∃ Φ : ∀ b,ClutchingFiber f hf b ≃L[ℂ] MarkedCotangent a b,
        ∀ b v,e ⟨b,v⟩=⟨b,Φ b v⟩) ↔
      winding (normalizedLoop (phaseMap f hf))=1 := by
  constructor
  · rintro ⟨e,Φ,he⟩
    have hh : ClutchingIsomorphic f identityBoundary hf identityBoundary_ne_zero := by
      refine ⟨e.trans (clutchingMarkedCotangentHomeomorph a).symm,
        fun b=>(Φ b).trans (clutchingMarkedCotangentFiberEquiv a b).symm,?_⟩
      intro b v
      change (clutchingMarkedCotangentHomeomorph a).symm (e ⟨b,v⟩)=_
      rw [he]
      exact clutchingMarkedCotangentHomeomorph_symm_fiber a b (Φ b v)
    exact ((clutching_isomorphic_iff _ _ hf _).mp hh).trans winding_identityBoundary
  · intro hw
    obtain ⟨e,Φ,he⟩ := (clutching_isomorphic_iff f identityBoundary hf identityBoundary_ne_zero).mpr
      (hw.trans winding_identityBoundary.symm)
    refine ⟨e.trans (clutchingMarkedCotangentHomeomorph a),
      fun b=>(Φ b).trans (clutchingMarkedCotangentFiberEquiv a b),?_⟩
    intro b v
    change clutchingMarkedCotangentHomeomorph a (e ⟨b,v⟩)=_
    rw [he]
    exact clutchingMarkedCotangentHomeomorph_fiber a b (Φ b v)

end WP.Geometry.ComplexClutching
