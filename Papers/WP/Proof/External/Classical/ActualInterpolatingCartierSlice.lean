import Papers.WP.Proof.External.Classical.ActualSurfaceIndexAtFiniteCut

/-! Integral Cartier slices with a finite evaluation test. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.AffineH1
open WP.External WP.AlgebraicGeometry WP.Geometry.SectionConormal

namespace WP.NefFoundations

open NativeCuts

variable {K : Type} [Field K] {T : Scheme.{0}} {q : T ⟶ Spec (CommRingCat.of K)}

/-- The actual scheme data used to prove the surface bound for a nonempty
first cycle. The two self-intersections may use moved Cartier members. -/
def InterpolatingCartierSlice (X Y Z : SurfacePointCut q) : Prop :=
  IsIntegral T ∧
  ∃ (L M : T.Modules) (ι κ : Type) (O : ι → T.Opens) (P : κ → T.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))
    (G : ∀ j, M.over (P j) ≅ SheafOfModules.unit (T.ringCatSheaf.over (P j)))
    (U V : Scheme.{0}) (a : U ⟶ T) (b : V ⟶ T),
    iSup O = ⊤ ∧ iSup P = ⊤ ∧ (∀ i, IsAffineOpen (O i)) ∧ (∀ j, IsAffineOpen (P j)) ∧
    IsIntegral U ∧ IsIntegral V ∧ IsClosedImmersion a ∧ IsClosedImmersion b ∧
    topologicalKrullDim U ≤ 1 ∧ topologicalKrullDim V ≤ 1 ∧
    Nonempty (lineDual (columnPower L O F 1) ≅ ideal a) ∧
    Nonempty (lineDual (columnPower M P G 1) ≅ ideal b) ∧
    CartierPoint a (columnPower L O F 1) X ∧ CartierPoint a (columnPower M P G 1) Y ∧
    CartierPoint b (columnPower M P G 1) Z ∧
    Interpolates q (columnPower M P G 1) (WP.Geometry.SectionConormal.evaluation Z.i)

/-- Zero first rank requires no cancellation by the rank. -/
theorem InterpolatingCartierSlice.index [IsProper q] {X Y Z : SurfacePointCut q}
    (h : InterpolatingCartierSlice X Y Z) :
    (X.rank : ℝ) * Z.rank ≤ (Y.rank : ℝ) ^ 2 := by
  by_cases hx : X.rank = 0
  · simpa only [hx, Nat.cast_zero, zero_mul] using sq_nonneg (Y.rank : ℝ)
  obtain ⟨it, L, M, ι, κ, O, P, F, G, U, V, a, b, hO, hP, ho, hp, iu, iv,
    ca, cb, da, db, ⟨ha⟩, ⟨hb⟩, xx, xy, yy, test⟩ := h
  let _ := proper_noetherian q
  let _ := proper_noetherian (a ≫ q)
  let _ : T.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  exact index_from_interpolation L M O P F G hO hP ho hp a b da db X Y Z ha hb xx xy yy test
    (Nat.pos_of_ne_zero hx)

/-- A common scale identifies three actual zero-cycle degrees with the
specified mixed intersections. Zero first rank needs no Cartier grid. -/
def ScaledInterpolatingCartierSlice (K : Type) [Field K] (μ : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ (T : Scheme.{0}) (q : T ⟶ Spec (CommRingCat.of K)) (_ : IsProper q)
    (X Y Z : SurfacePointCut q) (s : ℝ),
    s ≠ 0 ∧
    (actualProperCycleDegree q X.cycle : ℝ) = s * μ (k - 1) ∧
    (actualProperCycleDegree q Y.cycle : ℝ) = s * μ k ∧
    (actualProperCycleDegree q Z.cycle : ℝ) = s * μ (k + 1) ∧
    (0 < X.rank → InterpolatingCartierSlice X Y Z)

/-- The empty first cycle causes no division by zero. Only the square
of the common scale is cancelled. -/
theorem ScaledInterpolatingCartierSlice.teissier {M : ℕ → ℝ} {k : ℕ}
    (h : ScaledInterpolatingCartierSlice K M k) :
    M (k - 1) * M (k + 1) ≤ M k ^ 2 := by
  obtain ⟨T, q, hq, X, Y, Z, s, hs, h₁, h₂, h₃, hE⟩ := h
  rw [X.degree_eq, Int.cast_natCast] at h₁
  rw [Y.degree_eq, Int.cast_natCast] at h₂
  rw [Z.degree_eq, Int.cast_natCast] at h₃
  have hi : (X.rank : ℝ) * Z.rank ≤ (Y.rank : ℝ) ^ 2 := by
    by_cases hx : X.rank = 0
    · simpa only [hx, Nat.cast_zero, zero_mul] using sq_nonneg (Y.rank : ℝ)
    exact (hE (Nat.pos_of_ne_zero hx)).index
  rw [h₁, h₂, h₃, mul_mul_mul_comm, ← sq, mul_pow s (M k) 2] at hi
  exact le_of_mul_le_mul_left hi (sq_pos_of_ne_zero hs)

end WP.NefFoundations
