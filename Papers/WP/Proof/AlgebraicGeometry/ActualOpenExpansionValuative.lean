import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionIdentification
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkReduction

/-! For a new mark, only a collision at the closed point can obstruct extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace OpenExpansion

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

open FreshMark
local notation "p" => F.prestable.projection
local notation "b" => base F
local notation "q" => pullback.snd p b


variable [IsLocallyNoetherian S] [S.IsSeparated]

attribute [local instance] proper noeth sep psep

variable {V L : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field L] [Algebra V L] [IsFractionRing V L]

local notation "A" => Spec (CommRingCat.of V)
local notation "k" => Spec (CommRingCat.of L)
local notation "η" => Spec.algebraMap V L
local notation "o" => IsLocalRing.closedPoint V

variable (G : StableMarkedCurveFamily (Spec (CommRingCat.of L)) g (n + 1))
    (hG : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (u : Spec (CommRingCat.of V) ⟶ S)
    (e : actualStableSelectedMarks Fin.castSuccEmb G hG ⟶
      cartesianStableFamily F (Spec.algebraMap V L ≫ u))

local notation "x" => G.prestable.marks (Fin.last n)
local notation "j" => pullback.fst p (η ≫ u)

omit [IsFractionRing V L] in
theorem avoids (ground : S ⟶ Spec (CommRingCat.of ℂ))
    (a : A ⟶ F.prestable.curve) (ha : η ≫ a = x ≫ e.iso.hom ≫ j)
    (hd : ∀ i, a o ∉ Set.range (F.prestable.marks i)) :
    ∃ E : StableMarkedCurveFamily A g (n + 1), Nonempty (G ⟶ cartesianStableFamily E η) := by
  obtain ⟨w, hw, hb⟩ := parameter_map F G hG (η ≫ u) e ground
  have hi : Set.range a ⊆ Set.range (point F) := by
    have h₀ := (mem_point_range F (a o)).mpr hd
    rw [point, Scheme.Opens.range_ι] at h₀ ⊢
    rintro _ ⟨y, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint y).map a.continuous).mem_open
      (parameterOpen F).isOpen h₀
  let z := IsOpenImmersion.lift (point F) a hi
  have hz : z ≫ point F = a := IsOpenImmersion.lift_fac _ _ _
  have he : w ≫ inc F = η ≫ z := by
    apply (cancel_mono (point F)).mp
    rw [Category.assoc, inc_point, hw, Category.assoc, hz, ha]
  have ht : (η ≫ z) ≫ b = η ≫ u := by
    rw [← he, Category.assoc, inc_base, hb]
  obtain ⟨r⟩ := identify F G hG (η ≫ u) e (η ≫ z) w he ht (by
    rw [Category.assoc, hz, ha])
  exact ⟨cartesianStableFamily (expanded F) z,
    ⟨r ≫ ((cartesianStableFamilyComposition z η).app (expanded F)).inv⟩⟩

theorem or_collision (ground : S ⟶ Spec (CommRingCat.of ℂ)) :
    (∃ E : StableMarkedCurveFamily A g (n + 1), Nonempty (G ⟶ cartesianStableFamily E η)) ∨
    ∃ (a : A ⟶ F.prestable.curve) (i : Fin n),
      η ≫ a = x ≫ e.iso.hom ≫ j ∧ a ≫ p = u ∧ a o = F.prestable.marks i (u o) := by
  have ht : (x ≫ e.iso.hom ≫ j) ≫ p = η ≫ u := by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc e.iso.hom,
      show e.iso.hom ≫ pullback.snd p (η ≫ u) = G.prestable.projection from e.hom_over,
      ← Category.assoc, G.prestable.section_eq, Category.id_comp]
  let Q : ValuativeCommSq p :=
    { R := V, «K» := L, i₁ := x ≫ e.iso.hom ≫ j, i₂ := u, commSq := ⟨ht⟩ }
  have hp := F.prestable.proper
  rw [IsProper.eq_valuativeCriterion] at hp
  have hv : ValuativeCriterion p := hp.1.1.1
  obtain ⟨a, ha, hu⟩ := (hv.existence Q).exists_lift
  by_cases hd : ∀ i, a o ∉ Set.range (F.prestable.marks i)
  · exact Or.inl (avoids F G hG u e ground a ha hd)
  push Not at hd
  obtain ⟨i, y, hy⟩ := hd
  refine Or.inr ⟨a, i, ha, hu, ?_⟩
  have he := congrArg p hy
  change a ≫ p = u at hu
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, F.prestable.section_eq, hu] at he
  exact hy.symm.trans (congrArg (F.prestable.marks i) he)

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
