import Papers.WP.Proof.AlgebraicGeometry.ActualProjSaturatedCartierResidual
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! Iterating the actual projective residual retains the kernel ideal at
each Cartier step and reaches dimension at most zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry

universe u

/-- A sequence of effective Cartier immersions with the stated composite
into the original scheme. Each equation generates its own kernel ideal. -/
inductive ActualSchemeCartierFlag : (n : ℕ) → {X Y : Scheme.{u}} → (Y ⟶ X) → Prop
  | nil (X : Scheme.{u}) : ActualSchemeCartierFlag 0 (𝟙 X)
  | cons {n : ℕ} {X Y Z : Scheme.{u}} (i : Y ⟶ X) (j : Z ⟶ Y) :
      IsClosedImmersion i →
      (∀ x : X, ∃ (U : X.affineOpens) (r : Γ(X, U)),
        x ∈ U.val ∧ i.ker.ideal U = Ideal.span {r} ∧ r ∈ nonZeroDivisorsRight Γ(X, U)) →
      ActualSchemeCartierFlag n j → ActualSchemeCartierFlag (n + 1) (j ≫ i)

/-- The composite of the actual Cartier steps is a closed immersion. -/
theorem ActualSchemeCartierFlag.isClosedImmersion {n : ℕ} {X Y : Scheme.{u}} {i : Y ⟶ X}
    (h : ActualSchemeCartierFlag n i) : IsClosedImmersion i := by
  induction h with
  | nil X => infer_instance
  | cons i j hi _ _ hj =>
    let : IsClosedImmersion i := hi
    let : IsClosedImmersion j := hj
    infer_instance

set_option maxHeartbeats 1000000 in
-- Elaborating the recursive step uses both of the original homogeneous quotient gradings.
/-- A fixed basepoint-free linear system on the original Proj gives as
many actual Cartier steps as the dimension bound. The terminal scheme
has dimension at most zero. -/
theorem exists_actualProj_saturatedCartierFlag {K : Type u} [Field K] [Infinite K]
    {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∀ {A : Type u} [CommRing A] [Algebra K A] [IsNoetherianRing A]
      (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] [NoetherianSpace (Proj 𝒜)],
      (∀ x : Proj 𝒜, ∃ a : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (a : A)) →
      topologicalKrullDim (Proj 𝒜) ≤ n →
      ∃ (Y : Scheme.{u}) (i : Y ⟶ Proj 𝒜),
        ActualSchemeCartierFlag n i ∧ topologicalKrullDim Y ≤ 0 := by
  induction n with
  | zero =>
    intro A _ _ _ 𝒜 _ _ _ hDim
    exact ⟨Proj 𝒜, 𝟙 _, .nil _, by simpa only [Nat.cast_zero] using hDim⟩
  | succ n ih =>
    intro A _ _ _ 𝒜 _ _ hBase hDim
    obtain ⟨s, hClosed, hNoeth, hDrop, hCartier, _, hBaseResidual⟩ :=
      exists_actualProj_saturatedCartier_residual 𝒜 hd hBase hDim
    let G := actualProjSaturatedLinearGrade 𝒜
    let q := actualHomogeneousQuotientLinearMk 𝒜 (actualProjIrrelevantTorsionIdeal 𝒜)
    let J := actualProjSingleSectionIdeal (q.2 s.property)
    let T := actualHomogeneousQuotientLinearGrade G J
    let q' := actualHomogeneousQuotientLinearMk G J
    let i := (actualHomogeneousQuotientLinearProjIso G J).hom ≫
      (actualProjSingleSectionInclusion (q.2 s.property) ≫ (actualProjSaturatedLinearIso 𝒜).hom)
    let : NoetherianSpace (Proj T) := hNoeth
    have hBaseT (x : Proj T) : ∃ a : T d, x ∈ Proj.basicOpen T a.val := by
      obtain ⟨a, ha⟩ := hBaseResidual x
      exact ⟨⟨q' (q a.val), q'.2 (q.2 a.property)⟩, ha⟩
    have hDimT : topologicalKrullDim (Proj T) ≤ n :=
      ENat.WithBot.lt_add_one_iff.mp (by simpa only [Nat.cast_succ] using hDrop)
    obtain ⟨Y, j, hFlag, hZero⟩ := ih T hBaseT hDimT
    exact ⟨Y, j ≫ i, .cons i j hClosed hCartier hFlag, hZero⟩

/-- For the original proper Proj, the terminal scheme of the Cartier flag
is finite over the field with its full scheme structure. -/
theorem exists_actualProj_finite_saturatedCartierFlag
    {K A : Type u} [Field K] [Infinite K] [CommRing A] [Algebra K A] [IsNoetherianRing A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] [NoetherianSpace (Proj 𝒜)]
    (p : Proj 𝒜 ⟶ Spec (CommRingCat.of K)) [IsProper p]
    {d n : ℕ} (hd : 0 < d)
    (hBase : ∀ x : Proj 𝒜, ∃ a : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (a : A))
    (hDim : topologicalKrullDim (Proj 𝒜) ≤ n) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ Proj 𝒜), ActualSchemeCartierFlag n i ∧ IsFinite (i ≫ p) := by
  obtain ⟨Y, i, hFlag, hZero⟩ := exists_actualProj_saturatedCartierFlag hd n 𝒜 hBase hDim
  let : IsClosedImmersion i := hFlag.isClosedImmersion
  let g := i ≫ p
  let : IsProper g := inferInstanceAs (IsProper (i ≫ p))
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  let : IsLocallyArtinian Y := IsLocallyArtinian.of_topologicalKrullDim_le_zero hZero
  let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  let : Finite Y := finite_of_compact_of_discrete
  let : LocallyQuasiFinite g :=
    LocallyQuasiFinite.of_finite_preimage_singleton g fun _ => Set.toFinite _
  exact ⟨Y, i, hFlag, IsFinite.of_isProper_of_locallyQuasiFinite g⟩

end WP.AlgebraicGeometry
