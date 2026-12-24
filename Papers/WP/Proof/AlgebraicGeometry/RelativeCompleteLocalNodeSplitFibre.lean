import Papers.WP.Proof.AlgebraicGeometry.RelativeCompleteLocalNodePresentation

/-! Split closed-fibre nodes give the exact complete local hypersurface over the original base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsLocalRing MvPowerSeries

namespace WP.AlgebraicGeometry

variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
  [IsNoetherianRing B] [IsAdicComplete (maximalIdeal A) A] [IsAdicComplete (maximalIdeal B) B]
  [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]

local notation "P" => MvPowerSeries (Fin 2) A
local notation "J" => Ideal.map (algebraMap A B) (maximalIdeal A)
local notation "K" => Ideal.span ({X 0 * X 1} : Set P) ⊔ Ideal.map (algebraMap A P) (maximalIdeal A)

/-- A closed-fibre power-series chart lifts to the complete local algebra and reduces to the original chart. -/
theorem completeLocalNodalPresentation_of_closedFibre (g : P →ₐ[A] B ⧸ J) (hg : Function.Surjective g)
    (hgker : RingHom.ker g.toRingHom = K) :
    ∃ h ∈ maximalIdeal A, ∃ e : (P ⧸ Ideal.span {X 0 * X 1 - C h}) ≃ₐ[A] B,
      (Ideal.Quotient.mkₐ A J).comp (e.toAlgHom.comp (Ideal.Quotient.mkₐ A _)) = g := by
  let q : B →ₐ[A] B ⧸ J := Ideal.Quotient.mkₐ A J
  have hJ : J ≤ maximalIdeal B := map_maximalIdeal_le _
  let : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hJ)
  let : IsLocalRing (B ⧸ J) := .of_surjective' q.toRingHom Ideal.Quotient.mk_surjective
  let : IsLocalHom q.toRingHom := .of_surjective _ Ideal.Quotient.mk_surjective
  let : IsLocalHom g.toRingHom := .of_surjective _ hg
  have hq (b : B) : q b ∈ maximalIdeal (B ⧸ J) ↔ b ∈ maximalIdeal B := by
    change b ∈ (maximalIdeal (B ⧸ J)).comap q.toRingHom ↔ _
    rw [IsLocalRing.maximalIdeal_comap]
  have hgmax (i : Fin 2) : g (X i) ∈ maximalIdeal (B ⧸ J) := by
    apply map_maximalIdeal_le g.toRingHom
    apply Ideal.mem_map_of_mem
    change ¬ IsUnit (X i : P)
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  obtain ⟨u, huq⟩ := Ideal.Quotient.mk_surjective (g (X 0))
  obtain ⟨v, hvq⟩ := Ideal.Quotient.mk_surjective (g (X 1))
  have hu : u ∈ maximalIdeal B := (hq u).mp (huq ▸ hgmax 0)
  have hv : v ∈ maximalIdeal B := (hq v).mp (hvq ▸ hgmax 1)
  have hdecomp (b : B) : ∃ a : A, ∃ c d e : B,
      b = algebraMap A B a + u * c + v * d + e ∧ e ∈ J ∧
        (b ∈ maximalIdeal B → a ∈ maximalIdeal A) := by
    obtain ⟨p, hp⟩ := hg (q b)
    obtain ⟨c, d, hcd⟩ := binaryPowerSeries_eq_constant_add_variables p
    obtain ⟨c', hc⟩ := Ideal.Quotient.mk_surjective (g c)
    obtain ⟨d', hd⟩ := Ideal.Quotient.mk_surjective (g d)
    let a := constantCoeff p
    let w := algebraMap A B a + u * c' + v * d'
    have hw : q w = q b := by
      have hp' := congrArg g hcd
      rw [map_add, map_add, map_mul, map_mul, hp, ← huq, ← hvq, ← hc, ← hd] at hp'
      have hgc : g (C (constantCoeff p)) = q (algebraMap A B a) := (g.commutes a).trans (q.commutes a).symm
      rw [hgc] at hp'
      simpa only [q, w, map_add, map_mul, Ideal.Quotient.mkₐ_eq_mk] using hp'.symm
    refine ⟨a, c', d', b - w, ?_, Ideal.Quotient.eq.mp hw.symm, ?_⟩
    · dsimp [w]
      ring
    · intro hb
      have hgp : g p ∈ maximalIdeal (B ⧸ J) := by rw [hp]; exact (hq b).mpr hb
      exact fun ha => hgp ((MvPowerSeries.isUnit_iff_constantCoeff.mpr ha).map g.toRingHom)
  have hres : Function.Surjective ((residue B).comp (algebraMap A B)) := by
    intro b
    obtain ⟨b, rfl⟩ := residue_surjective b
    obtain ⟨a, c, d, e, hb, he, _⟩ := hdecomp b
    refine ⟨a, ?_⟩
    change residue B (algebraMap A B a) = residue B b
    rw [hb, map_add, map_add, map_add, map_mul, map_mul, (residue_eq_zero_iff u).mpr hu,
      (residue_eq_zero_iff v).mpr hv, (residue_eq_zero_iff e).mpr (hJ he)]
    simp
  have hmax : maximalIdeal B ≤ J ⊔ Ideal.span {u, v} := by
    intro b hb
    obtain ⟨a, c, d, e, hsum, he, ha⟩ := hdecomp b
    have huc : u * c ∈ Ideal.span ({u, v} : Set B) := Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    have hvd : v * d ∈ Ideal.span ({u, v} : Set B) := Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    apply Submodule.mem_sup.mpr
    refine ⟨algebraMap A B a + e, (J).add_mem (Ideal.mem_map_of_mem _ (ha hb)) he, u * c + v * d,
      (Ideal.span {u, v}).add_mem huc hvd, ?_⟩
    rw [hsum]
    ring
  have huv : u * v ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hxy : X 0 * X 1 ∈ RingHom.ker g.toRingHom := by
      rw [hgker]
      exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
    change g (X 0 * X 1) = 0 at hxy
    simpa only [map_mul, ← huq, ← hvq] using hxy
  exact completeLocalNodalPresentation_of_coordinate_lifts u v hu hv hres hmax huv g ⟨huq.symm, hvq.symm⟩ hgker

/-- For the actual split closed-fibre node over the residue field, the flat complete local algebra is a binary hypersurface with a parameter in the base maximal ideal. -/
theorem completeLocalNodalPresentation_of_splitNode
    (e : (MvPowerSeries (Fin 2) (ResidueField A) ⧸
      Ideal.span ({X 0 * X 1} : Set (MvPowerSeries (Fin 2) (ResidueField A)))) ≃ₐ[A] B ⧸ J) :
    ∃ h ∈ maximalIdeal A, Nonempty ((P ⧸ Ideal.span {X 0 * X 1 - C h}) ≃ₐ[A] B) := by
  let e₀ := (nodalPowerSeriesClosedFibreEquiv A).trans e
  let g := e₀.toAlgHom.comp (Ideal.Quotient.mkₐ A K)
  have hker : RingHom.ker g.toRingHom = K := by
    ext p
    change e₀ (Ideal.Quotient.mk K p) = 0 ↔ p ∈ K
    rw [map_eq_zero_iff e₀ e₀.injective, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨h, hh, e', _⟩ := completeLocalNodalPresentation_of_closedFibre g
    (e₀.surjective.comp Ideal.Quotient.mk_surjective) hker
  exact ⟨h, hh, ⟨e'⟩⟩

end WP.AlgebraicGeometry
