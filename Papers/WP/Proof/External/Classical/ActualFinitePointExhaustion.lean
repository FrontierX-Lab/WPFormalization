import Papers.WP.Proof.External.Classical.ActualAffineSectionGeneration

/-! A single exponent for a finite-dimensional target by lifting sections one at a time. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


open WP.Geometry.ModuleHomSheaf.LineFrame

variable {T : Scheme.{0}} {L : T.Modules} {U : T.Opens}
    (e : (lineDual L).over U ≅ (unit T).over U)

local notation "P" => powerStep L
local notation "N" => lineStep L

variable {K : Type} [Field K] {q : T ⟶ Spec (CommRingCat.of K)}
    {A B : T.Modules}

/-- The comparison with each power of the frame. -/
def towerFrame (d : B ≅ (N).obj B) : ∀ n, B ≅ (P n).obj B
  | 0 => Iso.refl _
  | j + 1 => towerFrame d j ≪≫ (P j).mapIso d

theorem nativeSections_natural (q : T ⟶ Spec (CommRingCat.of K))
    (f : A ⟶ B) (x : globalSpace q A) :
    nativeSections q B (nativeMap q f 0 x) =
      Scheme.Modules.Hom.app f ⊤ (nativeSections q A x) := by
  let _ := structureHasExt T
  exact (Sheaf.H.equiv₀_naturality isTerminalTop
    ((SheafOfModules.toSheaf T.ringCatSheaf).map f) x).symm

variable (q) (L) (r : A ⟶ B) (d : B ≅ (lineStep L).obj B)

private def liftSpace (j : ℕ) : Submodule K (globalSpace q B) :=
  (towerMap q L r j).range.comap (nativeMap q (towerFrame d j).hom 0)

private theorem liftSpace_mono (f : A ⟶ (N).obj A) (w : r ≫ d.hom = f ≫ (N).map r)
    (j : ℕ) : liftSpace L q r d j ≤ liftSpace L q r d (j + 1) := by
  intro z hz
  obtain ⟨x, hx⟩ := hz
  refine ⟨nativeMap q ((P j).map f) 0 x, ?_⟩
  change nativeMap q ((P j).map r) 0 x = nativeMap q (towerFrame d j).hom 0 z at hx
  change nativeMap q ((P j).map ((N).map r)) 0 (nativeMap q ((P j).map f) 0 x) =
    nativeMap q ((towerFrame d j).hom ≫ (P j).map d.hom) 0 z
  rw [global_comp, ← hx, ← global_comp, ← global_comp, ← Functor.map_comp, ← Functor.map_comp, w]

/-- It suffices to lift each individual section into one power. -/
theorem interpolates_of_lifts (f : A ⟶ (N).obj A) (w : r ≫ d.hom = f ≫ (N).map r)
    (hb : Module.Finite K (globalSpace q B))
    (h : ∀ z : Γ(B, ⊤), ∃ (n : ℕ) (x : Γ((P n).obj A, ⊤)),
      Scheme.Modules.Hom.app ((P n).map r) ⊤ x =
        Scheme.Modules.Hom.app (towerFrame d n).hom ⊤ z) :
    Interpolates q L r := by
  have lift (z : globalSpace q B) : ∃ j, z ∈ liftSpace L q r d j := by
    obtain ⟨j, x, hx⟩ := h (nativeSections q B z)
    obtain ⟨y, hy⟩ := (nativeSections q ((P j).obj A)).surjective x
    refine ⟨j, y, ?_⟩
    apply (nativeSections q ((P j).obj B)).injective
    change nativeSections q _ (nativeMap q ((P j).map r) 0 y) =
      nativeSections q _ (nativeMap q (towerFrame d j).hom 0 z)
    rw [nativeSections_natural, nativeSections_natural]
    exact (congrArg (Scheme.Modules.Hom.app ((P j).map r) ⊤) hy).trans hx
  obtain ⟨j, hj⟩ := finite_degree_of_exhaustion _ (liftSpace_mono L q r d f w) lift
  refine ⟨⟨j, ?_⟩, f, d, w⟩
  intro v
  obtain ⟨z, rfl⟩ := (globalIso q (towerFrame d j)).surjective v
  exact show z ∈ liftSpace L q r d j by rw [hj]; trivial

end WP.NefFoundations.NativeCuts
