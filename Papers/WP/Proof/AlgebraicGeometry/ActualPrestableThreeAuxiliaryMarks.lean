import Papers.WP.Proof.AlgebraicGeometry.ActualProjectionPoleSupportAndResidues

/-! Three disjoint auxiliary points on every component of an original nodal field curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary

open IsLocalRing TopologicalSpace
local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [IsReduced X] {g : ℕ}
    (p : X ⟶ pt K) [LocallyOfFinitePresentation p] (P : PrestableFieldFibre p g)
local notation "o" => closedPoint K

include P

private theorem meet_components (T : Set X) (hT : T.Finite) :
    ∃ U : Set X, U.Finite ∧
      (∀ x ∈ U, x ∉ T ∧ ∃ z : pt K ⟶ X, z ≫ p = 𝟙 _ ∧ z o = x) ∧
      ∀ C ∈ irreducibleComponents X, ∃ x ∈ U, x ∈ C := by
  classical
  obtain ⟨f,a,hf,hfin,hflat,_,havoid,_⟩ :=
    exists_actualNodalCurve_reducedFibre_meeting_all_components p P T hT
  obtain ⟨m,z,hz,_,hr,hc⟩ := exists_actualProjectionPoleSupport_sections p f hf {a}
    (Finset.singleton_nonempty _)
  refine ⟨_, Set.finite_range (fun i => z i o), ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    refine ⟨?_, z i, hz i, rfl⟩
    have h : z i o ∈ actualProjectionPoleSupport f {a} := hr ▸ Set.mem_range_self i
    obtain ⟨b,hb,h⟩ := Set.mem_iUnion₂.mp h
    rw [show b = a from Finset.mem_singleton.mp hb] at h
    exact (havoid h).2
  · intro C hC
    obtain ⟨i, hi⟩ := hc C hC
    exact ⟨_, Set.mem_range_self i, hi⟩

theorem three_marks (T : Set X) (hT : T.Finite) :
    ∃ (m : ℕ) (z : Fin m → (pt K ⟶ X)), (∀ i, z i ≫ p = 𝟙 _) ∧
      Function.Injective (fun i => z i o) ∧ (∀ i, z i o ∉ T) ∧
      ∀ C ∈ irreducibleComponents X, ∃ a : Fin 3 ↪ Fin m, ∀ i, z (a i) o ∈ C := by
  classical
  obtain ⟨A,hA,hA',a⟩ := meet_components p P T hT
  obtain ⟨B,hB,hB',b⟩ := meet_components p P _ (hT.union hA)
  obtain ⟨D,hD,hD',d⟩ := meet_components p P _ ((hT.union hA).union hB)
  let S := A ∪ B ∪ D
  let _ : Fintype S := ((hA.union hB).union hD).fintype
  have he (x : S) : ∃ z : pt K ⟶ X, z ≫ p = 𝟙 _ ∧ z o = x.val ∧ x.val ∉ T := by
    rcases x.property with (h|h)|h
    · obtain ⟨hn,z,hz,hu⟩ := hA' x h
      exact ⟨z,hz,hu,hn⟩
    · obtain ⟨hn,z,hz,hu⟩ := hB' x h
      exact ⟨z,hz,hu,fun h => hn (.inl h)⟩
    · obtain ⟨hn,z,hz,hu⟩ := hD' x h
      exact ⟨z,hz,hu,fun h => hn (.inl (.inl h))⟩
  choose z hz hx hn using he
  let e := Fintype.equivFin S
  refine ⟨_, z ∘ e.symm, fun i => hz _, ?_, fun i => (hx _).symm ▸ hn _, ?_⟩
  · intro i j hij
    change z _ o = z _ o at hij
    rw [hx,hx] at hij
    exact e.symm.injective (Subtype.ext hij)
  · intro C hC
    obtain ⟨x,hxA,hxC⟩ := a C hC
    obtain ⟨y,hyB,hyC⟩ := b C hC
    obtain ⟨w,hwD,hwC⟩ := d C hC
    let u : Fin 3 → S := ![⟨x,.inl (.inl hxA)⟩, ⟨y,.inl (.inr hyB)⟩, ⟨w,.inr hwD⟩]
    have hi : Function.Injective u := by
      have hxy : x ≠ y := fun h => (hB' y hyB).1 (.inr (h ▸ hxA))
      have hxw : x ≠ w := fun h => (hD' w hwD).1 (.inl (.inr (h ▸ hxA)))
      have hyw : y ≠ w := fun h => (hD' w hwD).1 (.inr (h ▸ hyB))
      intro i j hij
      have h := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp [u, hxy,hxw,hyw,hxy.symm,hxw.symm,hyw.symm] at h ⊢
    refine ⟨⟨e ∘ u, e.injective.comp hi⟩, fun i => ?_⟩
    change z (e.symm (e (u i))) o ∈ C
    rw [e.symm_apply_apply,hx]
    fin_cases i
    · exact hxC
    · exact hyC
    · exact hwC

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary
