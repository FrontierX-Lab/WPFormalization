import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeReciprocalPolePencil

/-! A single function with simultaneous double poles defines a relative line map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}}

private theorem reciprocal_patch (U B : X.Opens) (t a : Γ(X, U)) (f : Γ(X, B))
    (ht : X.basicOpen t = U ⊓ B)
    (hf : actualPoleRestrict (show U ⊓ B ≤ U from inf_le_left) t ^ 2 *
      actualPoleRestrict inf_le_right f = actualPoleRestrict inf_le_left (1 + t * a)) :
    let A := X.basicOpen (1 + t * a)
    ∃ e : Γ(X, A), U ≤ A ⊔ B ∧ X.basicOpen e = A ⊓ B ∧
      actualPoleRestrict (show A ⊓ B ≤ A from inf_le_left) e *
        actualPoleRestrict inf_le_right f = 1 := by
  let b := 1 + t * a
  let A := X.basicOpen b
  have hA : A ≤ U := X.basicOpen_le b
  have hu : IsUnit (actualPoleRestrict hA b) := X.toRingedSpace.isUnit_res_basicOpen b
  let w := hu.unit
  let g : Γ(X, A) := actualPoleRestrict hA t ^ 2 * (↑w⁻¹ : Γ(X, A))
  refine ⟨g, ?_, ?_, ?_⟩
  · have h := X.basicOpen_add_le b (-(t * a))
    rw [show b + -(t * a) = 1 by simp [b], X.basicOpen_one] at h
    apply h.trans (sup_le_sup_left ?_ A)
    rw [← neg_one_mul, X.basicOpen_mul, X.basicOpen_mul, ht]
    exact inf_le_right.trans (inf_le_left.trans inf_le_right)
  · change X.basicOpen (actualPoleRestrict hA t ^ 2 * (↑w⁻¹ : Γ(X, A))) = _
    rw [X.basicOpen_mul, X.basicOpen_of_isUnit (w⁻¹).isUnit,
      inf_eq_left.mpr (X.basicOpen_le _), pow_two, X.basicOpen_mul, inf_idem,
      Scheme.basicOpen_res, ht, ← inf_assoc, inf_eq_left.mpr hA]
  · let hAB : A ⊓ B ≤ U ⊓ B := inf_le_inf_right B hA
    let r : Γ(X, A) ⟶ Γ(X, A ⊓ B) := actualPoleRestrict inf_le_left
    have h := congrArg (actualPoleRestrict hAB) hf
    rw [map_mul, map_pow, actualPoleRestrict_comp, actualPoleRestrict_comp,
      actualPoleRestrict_comp] at h
    change r (actualPoleRestrict hA t ^ 2 * (↑w⁻¹ : Γ(X, A))) *
      actualPoleRestrict inf_le_right f = 1
    rw [map_mul, map_pow, actualPoleRestrict_comp, mul_right_comm, h]
    change actualPoleRestrict (show A ⊓ B ≤ U from inf_le_left.trans hA) b * r (↑w⁻¹) = 1
    rw [← actualPoleRestrict_comp (show A ⊓ B ≤ A from inf_le_left) hA b]
    change r w.val * r (↑w⁻¹) = 1
    rw [← map_mul, show w.val * (↑w⁻¹ : Γ(X, A)) = 1 from w.mul_inv, map_one]

private theorem restrict_inverse {U B V : X.Opens} (h : V ≤ U) (k : V ≤ B)
    (g : Γ(X, U)) (f : Γ(X, B))
    (he : actualPoleRestrict (show U ⊓ B ≤ U from inf_le_left) g *
      actualPoleRestrict inf_le_right f = 1) :
    actualPoleRestrict h g * actualPoleRestrict k f = 1 := by
  have e := congrArg (actualPoleRestrict (le_inf h k)) he
  rwa [map_mul, actualPoleRestrict_comp, actualPoleRestrict_comp, map_one] at e

variable {m : ℕ} (U : Fin m → X.Opens) (B : X.Opens)

set_option maxHeartbeats 1700000 in
-- The reciprocal patches have different domains and glue on their actual union.
/-- The same function is inverted near all its poles. Each pair of distinct charts
meets inside the prescribed complement, where the inverse is unique. -/
theorem exists_actualExclusiveReciprocalSection (hU : iSup U = ⊤)
    (hOff : ∀ i j, i ≠ j → U i ⊓ U j ≤ B) (t : ∀ i, Γ(X, U i))
    (ht : ∀ i, X.basicOpen (t i) = U i ⊓ B) (f : Γ(X, B))
    (hf : ∀ i, ∃ a : Γ(X, U i),
      actualPoleRestrict (show U i ⊓ B ≤ U i from inf_le_left) (t i) ^ 2 *
        actualPoleRestrict inf_le_right f = actualPoleRestrict inf_le_left (1 + t i * a)) :
    ∃ (V : X.Opens) (g : Γ(X, V)), V ⊔ B = ⊤ ∧ X.basicOpen g = V ⊓ B ∧
      actualPoleRestrict (show V ⊓ B ≤ V from inf_le_left) g *
        actualPoleRestrict inf_le_right f = 1 := by
  choose a ha using hf
  let A (i : Fin m) := X.basicOpen (1 + t i * a i)
  have hA (i : Fin m) : A i ≤ U i := X.basicOpen_le _
  choose e hcov hopen hinv using fun i => reciprocal_patch (U i) B (t i) (a i) f (ht i) (ha i)
  have compatible : TopCat.Presheaf.IsCompatible (structureAb X).obj A e := by
    intro i j
    by_cases h : i = j
    · subst j
      rfl
    · let W := A i ⊓ A j
      have hW : W ≤ B := (inf_le_inf (hA i) (hA j)).trans (hOff i j h)
      let x : Γ(X, W) := actualPoleRestrict inf_le_left (e i)
      let y : Γ(X, W) := actualPoleRestrict inf_le_right (e j)
      let z : Γ(X, W) := actualPoleRestrict hW f
      have hx : x * z = 1 := restrict_inverse inf_le_left hW (e i) f (hinv i)
      have hy : y * z = 1 := restrict_inverse inf_le_right hW (e j) f (hinv j)
      change x = y
      calc
        x = x * (y * z) := by rw [hy, mul_one]
        _ = y * (x * z) := by ac_rfl
        _ = y := by rw [hx, mul_one]
  let V := iSup A
  obtain ⟨g, hg, _⟩ := TopCat.Sheaf.existsUnique_gluing' (structureAb X) A V
    (fun i => homOfLE (le_iSup A i)) le_rfl e compatible
  change Γ(X, V) at g
  have hv (i : Fin m) : actualPoleRestrict (le_iSup A i) g = e i := hg i
  refine ⟨V, g, ?_, ?_, ?_⟩
  · apply top_unique
    rw [← hU]
    exact iSup_le fun i => (hcov i).trans (sup_le_sup_right (le_iSup A i) B)
  · ext x
    constructor
    · intro hx
      have hxV : x ∈ V := X.basicOpen_le g hx
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxV
      have h : x ∈ X.basicOpen (e i) := by
        rw [← hv i, Scheme.basicOpen_res]
        exact ⟨hi, hx⟩
      rw [hopen i] at h
      exact ⟨hxV, h.2⟩
    · rintro ⟨hx, hb⟩
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      have h : x ∈ X.basicOpen (e i) := (hopen i).symm ▸ ⟨hi, hb⟩
      rw [← hv i, Scheme.basicOpen_res] at h
      exact h.2
  · apply TopCat.Presheaf.IsSheaf.section_ext (structureAb X).property
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ V from hx.1)
    let h : A i ⊓ B ≤ V ⊓ B := inf_le_inf_right B (le_iSup A i)
    refine ⟨A i ⊓ B, h, ⟨hi, hx.2⟩, ?_⟩
    change actualPoleRestrict h (actualPoleRestrict inf_le_left g *
      actualPoleRestrict inf_le_right f) = actualPoleRestrict h 1
    rw [map_mul, map_one, actualPoleRestrict_comp, actualPoleRestrict_comp,
      ← actualPoleRestrict_comp inf_le_left (le_iSup A i), hv]
    exact hinv i

/-- The finite-coordinate open of the relative pencil is exactly the given common complement. -/
theorem exists_actualExclusiveRelativePolePencil
    {R : Type} [CommRing R] (K : Type) [Field K] (ρ : Polynomial K →+* R)
    (q : X ⟶ Spec (CommRingCat.of R)) (hU : iSup U = ⊤)
    (hOff : ∀ i j, i ≠ j → U i ⊓ U j ≤ B) (t : ∀ i, Γ(X, U i))
    (ht : ∀ i, X.basicOpen (t i) = U i ⊓ B) (f : Γ(X, B))
    (hf : ∀ i, ∃ a : Γ(X, U i),
      actualPoleRestrict (show U i ⊓ B ≤ U i from inf_le_left) (t i) ^ 2 *
        actualPoleRestrict inf_le_right f = actualPoleRestrict inf_le_left (1 + t i * a)) :
    ∃ e : X ⟶ Line K R ρ, e ≫ toBase K R ρ = q ∧
      e ⁻¹ᵁ (polynomialChart K R ρ true).opensRange = B := by
  obtain ⟨V, g, hcov, hg, he⟩ := exists_actualExclusiveReciprocalSection U B hU hOff t ht f hf
  obtain ⟨e, heq, hb, _, _⟩ := exists_actualRelativeReciprocalPolePencil K ρ q V B g f hcov hg he
  exact ⟨e, heq, hb⟩

end WP.AlgebraicGeometry.MarkedCurves
