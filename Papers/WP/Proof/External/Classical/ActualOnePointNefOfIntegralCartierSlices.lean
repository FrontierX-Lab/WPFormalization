import Papers.WP.Proof.External.Classical.ActualIntegralCutFiniteness

/-! One-point nefness from actual integral Cartier curves and an untwisted structure sheaf. -/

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
def IntegralCartierSlice (X Y Z : SurfacePointCut q) : Prop :=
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
    Module.Finite K (actualNativeAffineModuleCohomology q (unit T) 1) ∧
    Module.Finite K (actualNativeAffineModuleCohomology q (unit T) 2)

/-- The three initial surface terms are consequences of these two finite
cohomology groups on a single sheaf. The curves require no finiteness data. -/
theorem IntegralCartierSlice.cartier [IsProper q] {X Y Z : SurfacePointCut q}
    (h : IntegralCartierSlice X Y Z) : CartierSlice X Y Z := by
  obtain ⟨it, L, M, ι, κ, O, P, F, G, U, V, a, b, hO, hP, ho, hp, iu, iv,
    ca, cb, da, db, ⟨ha⟩, ⟨hb⟩, xx, xy, yy, one, two⟩ := h
  let _ := proper_noetherian q
  let _ := proper_noetherian (a ≫ q)
  let _ := proper_noetherian (b ≫ q)
  let _ : T.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  refine ⟨it, inferInstance, inferInstance, L, M, ι, κ, O, P, F, G, U, V, a, b,
    hO, hP, ho, hp, iu, inferInstance, inferInstance, inferInstance, ca, cb, da, db,
    ⟨ha⟩, ⟨hb⟩, xx, xy, yy, ?_⟩
  exact surface_origins_from_unit L M O P F G hO hP a b db ha hb yy
    (surfaceFinite_unit q one two) (curveFinite_cut q a da) (curveFinite_cut q b db)

/-- A common scale identifies three actual zero-cycle degrees with the
specified mixed intersections. Zero first rank needs no Cartier grid. -/
def ScaledIntegralCartierSlice (K : Type) [Field K] (μ : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ (T : Scheme.{0}) (q : T ⟶ Spec (CommRingCat.of K)) (_ : IsProper q)
    (X Y Z : SurfacePointCut q) (s : ℝ),
    s ≠ 0 ∧
    (actualProperCycleDegree q X.cycle : ℝ) = s * μ (k - 1) ∧
    (actualProperCycleDegree q Y.cycle : ℝ) = s * μ k ∧
    (actualProperCycleDegree q Z.cycle : ℝ) = s * μ (k + 1) ∧
    (0 < X.rank → IntegralCartierSlice X Y Z)

theorem ScaledIntegralCartierSlice.cartier {μ : ℕ → ℝ} {k : ℕ}
    (h : ScaledIntegralCartierSlice K μ k) : ScaledCartierSlice K μ k := by
  obtain ⟨T, q, hq, X, Y, Z, s, hs, h₁, h₂, h₃, hX⟩ := h
  exact ⟨T, q, hq, X, Y, Z, s, hs, h₁, h₂, h₃, fun hx => (hX hx).cartier⟩

/-- Direct one-point interface. The only remaining data for each positive
integral pencil are the integral slices, two finite cohomology groups and degree
identifications in the given class algebra. -/
theorem actualOnePointNefOfIntegralCartierSlices {P : PsiTheory}
    (I : IntersectionRealization.{0} P) (g : ℕ)
    (cuts : ∀ i j u v k : ℕ, 1 ≤ k → k < dimension g 1 →
      let B := I.classes g 1
      let x := ((i : ℝ) + 1) • B.psi 0 + ((j : ℝ) + 1) • B.kappa₁
      let y := ((u : ℝ) + 1) • B.psi 0 + ((v : ℝ) + 1) • B.kappa₁
      ScaledIntegralCartierSlice K (fun t => B.integral (x ^ (dimension g 1 - t) * y ^ t)) k) :
    Nonempty (OnePointNefRealization.{0} P g) := by
  apply actualOnePointNefOfCartierSlices (K := K) I g
  intro i j u v k hk hd
  exact (cuts i j u v k hk hd).cartier

end WP.NefFoundations
