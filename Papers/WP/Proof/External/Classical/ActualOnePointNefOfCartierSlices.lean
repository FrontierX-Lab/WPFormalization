import Papers.WP.Proof.External.Classical.ActualOneCurveFromClosedIdeals
import Papers.WP.Proof.External.Classical.ActualOnePointNefViaOneCurve

/-!
# One-point nefness from original Cartier slices

The geometric input uses two framed modules and two closed curves on one
proper integral scheme. The three finite schemes are genuine Cartier
pullbacks and only three surface terms require cohomology finiteness.
There are no numerical inequalities, asymptotic assumptions or exact
sequence hypotheses in the slice.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.External WP.AlgebraicGeometry WP.Geometry.SectionConormal

namespace WP.NefFoundations

open NativeCuts

variable {K : Type} [Field K] {T : Scheme.{0}} {q : T ⟶ Spec (CommRingCat.of K)}

/-- The actual scheme data used to prove the surface bound for a nonempty
first cycle. The two self-intersections may use moved Cartier members. -/
def CartierSlice (X Y Z : SurfacePointCut q) : Prop :=
  IsIntegral T ∧ AlgebraicGeometry.IsNoetherian T ∧ T.IsSeparated ∧
  ∃ (L M : T.Modules) (ι κ : Type) (O : ι → T.Opens) (P : κ → T.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))
    (G : ∀ j, M.over (P j) ≅ SheafOfModules.unit (T.ringCatSheaf.over (P j)))
    (U V : Scheme.{0}) (a : U ⟶ T) (b : V ⟶ T),
    iSup O = ⊤ ∧ iSup P = ⊤ ∧ (∀ i, IsAffineOpen (O i)) ∧ (∀ j, IsAffineOpen (P j)) ∧
    IsIntegral U ∧ AlgebraicGeometry.IsNoetherian U ∧ IrreducibleSpace ↥V ∧
    NoetherianSpace ↥V ∧ IsClosedImmersion a ∧ IsClosedImmersion b ∧
    topologicalKrullDim U ≤ 1 ∧ topologicalKrullDim V ≤ 1 ∧
    Nonempty (lineDual (columnPower L O F 1) ≅ ideal a) ∧
    Nonempty (lineDual (columnPower M P G 1) ≅ ideal b) ∧
    CartierPoint a (columnPower L O F 1) X ∧ CartierPoint a (columnPower M P G 1) Y ∧
    CartierPoint b (columnPower M P G 1) Z ∧
    SurfaceFinite q (twistGrid L M O P F G 0 0) ∧ SurfaceFinite q (twistGrid L M O P F G 1 0) ∧
    SurfaceFinite q (twistGrid L M O P F G 0 1)

/-- Construct the one-curve exact grid from the original closed ideals. -/
theorem CartierSlice.twists {X Y Z : SurfacePointCut q} (h : CartierSlice X Y Z)
    (hx : 0 < X.rank) : Nonempty (OneCurveTwists X Y Z) := by
  obtain ⟨it, nt, st, L, M, ι, κ, O, P, F, G, U, V, a, b, hO, hP, ho, hp,
    iu, nu, iv, nv, ca, cb, da, db, ⟨ha⟩, ⟨hb⟩, xx, xy, yy, s₀, s₁, s₂⟩ := h
  exact idealOneCurveTwists L M O P F G hO hP ho hp a b da db X Y Z ha hb
    xx xy yy s₀ s₁ s₂ hx

/-- A common scale identifies three actual zero-cycle degrees with the
specified mixed intersections. Zero first rank needs no Cartier grid. -/
def ScaledCartierSlice (K : Type) [Field K] (μ : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ (T : Scheme.{0}) (q : T ⟶ Spec (CommRingCat.of K)) (_ : IsProper q)
    (X Y Z : SurfacePointCut q) (s : ℝ),
    s ≠ 0 ∧
    (actualProperCycleDegree q X.cycle : ℝ) = s * μ (k - 1) ∧
    (actualProperCycleDegree q Y.cycle : ℝ) = s * μ k ∧
    (actualProperCycleDegree q Z.cycle : ℝ) = s * μ (k + 1) ∧
    (0 < X.rank → CartierSlice X Y Z)

theorem ScaledCartierSlice.cycleCut {μ : ℕ → ℝ} {k : ℕ} (h : ScaledCartierSlice K μ k) :
    OneCurveCycleCut K μ k := by
  obtain ⟨T, q, hq, X, Y, Z, s, hs, h₁, h₂, h₃, hX⟩ := h
  exact ⟨T, q, hq, X, Y, Z, s, hs, h₁, h₂, h₃, fun hx => (hX hx).twists hx⟩

/-- Direct one-point interface. The only remaining data for each positive
integral pencil are the original geometric slices and their three degree
identifications in the given class algebra. -/
theorem actualOnePointNefOfCartierSlices {P : PsiTheory}
    (I : IntersectionRealization.{0} P) (g : ℕ)
    (cuts : ∀ i j u v k : ℕ, 1 ≤ k → k < dimension g 1 →
      let B := I.classes g 1
      let x := ((i : ℝ) + 1) • B.psi 0 + ((j : ℝ) + 1) • B.kappa₁
      let y := ((u : ℝ) + 1) • B.psi 0 + ((v : ℝ) + 1) • B.kappa₁
      ScaledCartierSlice K (fun t => B.integral (x ^ (dimension g 1 - t) * y ^ t)) k) :
    Nonempty (OnePointNefRealization.{0} P g) := by
  apply actualOnePointNefViaOneCurve (K := K) I g
  intro i j u v k hk hd
  exact (cuts i j u v k hk hd).cycleCut

end WP.NefFoundations
