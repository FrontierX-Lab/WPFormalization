import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSource

/-! The trinion bound on a single selected rational fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}



namespace Tail


open SepTree.Cutting
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
local notation "P" => Scheme.Modules.pullback


variable (C : StableMarkedCurveFamily k 0 3) (A : Family 0 (n + 1))
    [IsAffine A.base] [IsReduced A.base] (x : Point A.base)

open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.ModuleHomSheaf.Pullback
open Fibre.MarkDisk StableReal.Joint StableReal.Joint.Surface
open Deligne Deligne.Sections Deligne.Retained Deligne.Retained.Valuation

variable (X : StableMarkedCurveFamily k g (n + 1)) (Z : AtMark X)
    (u : X.prestable.curve ⟶ C.prestable.curve)
    (h : X.prestable.marks 0 ≫ u = 𝟙 k ≫ C.prestable.marks 0)
    (a : Retained.Chart C 0) (b : Retained.Chart X 0)
    (s : unit k ≅ markedCotangent C 0) (r : unit k ≅ markedCotangent X 0)

local notation "σ" => C.prestable.marks 0
local notation "τ" => X.prestable.marks 0
local notation "e₀" => Iso.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ))

open scoped Manifold
open Sphere Filter Metric
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable [Smooth C.prestable.projection]

variable {ι' : Type} {Y' : ι' → Family 0 (n + 1)} {B : Pieces Y' d}
    {j : Index Y'} {z : Model d} (hz : z ∈ (B j).coordinates.domain)

local notation "A₀" => B.family j
local notation "η" => StableMarkedFamilyOver.ground (A₀)
local notation "p" => FramedChart.coordinates (B j)
local notation "X₀" => StableMarkedFamilyOver.family (A₀)
local notation "τ₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable X₀)
local notation "f" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable X₀)
local notation "l" => FramedChart.frames (B j) 0

variable {hr : 2 < 2 * 0 + n} (U : UniformizesCurves hr)

theorem assemble
    (D : StableMarkedCurveFamily k 0 (n + 1)) [Smooth D.prestable.projection]
    (c : unit k ≅ markedCotangent D 0) (δ : ℝ) (hδ : 0 < δ)
    (v : D.prestable.curve ⟶ C.prestable.curve)
    (he : D.prestable.marks 0 ≫ v = 𝟙 k ≫ (σ))
    [IsIso v] (w : Fin 3 ↪ Fin (n + 1)) (hw : w 0 = 0)
    (hm : ∀ i, D.prestable.marks (w i) ≫ v = C.prestable.marks i)
    (hp : v ≫ C.prestable.projection = D.prestable.projection)
    (hk : δ < Complex.normSq (e₀ (unitCoefficient
      (Derivative.image (σ) (D.prestable.marks 0) s v (𝟙 k) he ≫ c.inv))))
    (φ : ℂ → ℂ) (hd : DifferentiableAt ℂ φ 0)
    (hφ : ∀ᶠ w in 𝓝 0, ∃ h : ⊤ ≤ (loc h₃ C false w).point ⁻¹ᵁ a.U.val,
      φ w = actualMarkedOpenEvaluation (loc h₃ C false w).point a.U.val h a.t) :
    testBound C U D (cotangentWeight hr U c)
        (Complex.normSq (deriv φ 0 * (a.psiUnit s : ℂ)) / δ) :=
  ⟨w, asIso v, hw, hm, hp, trinion_control C a s U D c δ hδ v he hk φ hd hφ⟩


omit [IsAffine A.base] [IsReduced A.base] [Smooth C.prestable.projection] in
theorem specialize_map
    (w : Fin 3 ↪ Fin (n + 1))
    (q : A.family.prestable.curve ⟶ C.prestable.curve)
    (hm : ∀ i, A.family.prestable.marks (w i) ≫ q = A.ground ≫ C.prestable.marks i)
    (hp : q ≫ C.prestable.projection = A.family.prestable.projection ≫ A.ground)
    (y : Point A.base) (hy : y ≫ A.ground = 𝟙 _) :
    let v := pullback.fst A.family.prestable.projection y ≫ q
    (∀ i, (cartesianStableFamily A.family y).prestable.marks (w i) ≫ v =
      C.prestable.marks i) ∧
      v ≫ C.prestable.projection = (cartesianStableFamily A.family y).prestable.projection := by
  let u := pullback.fst A.family.prestable.projection y ≫ q
  have ha (i) : (cartesianStableFamily A.family y).prestable.marks (w i) ≫ u =
      C.prestable.marks i := by
    have hb : (cartesianStableFamily A.family y).prestable.marks (w i) ≫
        pullback.fst A.family.prestable.projection y =
        y ≫ A.family.prestable.marks (w i) :=
          cartesianMarks_fst _ _ _ A.family.prestable.section_eq _
    unfold u
    rw [← Category.assoc,hb,Category.assoc,hm,← Category.assoc,hy,Category.id_comp]
  refine ⟨ha,?_⟩
  · change (pullback.fst A.family.prestable.projection y ≫ q) ≫ C.prestable.projection =
      pullback.snd A.family.prestable.projection y
    rw [Category.assoc,hp,← Category.assoc,pullback.condition,Category.assoc,
      hy,Category.comp_id]
end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
