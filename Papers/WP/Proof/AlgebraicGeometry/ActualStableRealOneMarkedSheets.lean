import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedCutoffs

/-! Count actual marked arrows in the full first coefficient chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))

open Pieces Filter
open scoped _root_.Topology ContDiff
variable (f : Frame)

local notation "j₄" => label true
private abbrev FourthRoots := ↥(rootsOfUnity 4 ℂ)

def rotate (x : Model 1) (u : FourthRoots) : Model 1 := fun _ => (u.val : ℂ) ^ 6 * x 0

theorem rotate_norm (x : Model 1) (u : FourthRoots) : ‖rotate x u‖ = ‖x‖ := by
  have hu : (u.val : ℂ) ^ 4 = 1 := (mem_rootsOfUnity' 4 _).mp u.property
  have h := congrArg norm hu
  rw [norm_pow, norm_one] at h
  have hn : ‖(u.val : ℂ)‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 4 ≠ 0)).mp (h.trans (one_pow _).symm)
  rw [model_norm, model_norm x, rotate, norm_mul, norm_pow, hn, one_pow, one_mul]

variable (x : Model 1)

def rootOf {y : Model 1} (a : (fullPieces f).curve j₄ x ⟶ (fullPieces f).curve j₄ y) :
    FourthRoots :=
  let e := homEquiv f j₄ j₄ x y a
  ⟨e.val, (mem_rootsOfUnity' 4 _).mpr (by
    have h : (e.val : ℂ) ^ 4 * 1 = 1 := e.property.1
    rwa [mul_one] at h)⟩

theorem rootOf_spec {y : Model 1}
    (a : (fullPieces f).curve j₄ x ⟶ (fullPieces f).curve j₄ y) :
    rotate x (rootOf f x a) = y := by
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact (homEquiv f j₄ j₄ x y a).property.2

theorem sheet_count {s : Set (Model 1)} (hs : ∀ y, ‖y‖ = ‖x‖ → y ∈ s) :
    Nat.card ((fullPieces f).Sheets j₄ j₄ x s) = 4 := by
  let t : (fullPieces f).Sheets j₄ j₄ x s → FourthRoots := fun a => rootOf f x a.2
  have hb : Function.Bijective t := by
    constructor
    · rintro ⟨⟨y,hy⟩,a⟩ ⟨⟨z,hz⟩,b⟩ h
      change rootOf f x a = rootOf f x b at h
      have e : y = z := (rootOf_spec f x a).symm.trans
        ((congrArg (rotate x) h).trans (rootOf_spec f x b))
      subst z
      have e₀ := congrArg Subtype.val h
      have he : a = b := (homEquiv f j₄ j₄ x y).injective (Subtype.ext e₀)
      subst b
      rfl
    · intro u
      let y := rotate x u
      let a := homEquiv f j₄ j₄ x y
      let v : {w : ℂˣ // (w : ℂ) ^ 4 * 1 = 1 ∧ (w : ℂ) ^ 6 * x 0 = y 0} :=
        ⟨u.val, (mul_one _).trans ((mem_rootsOfUnity' 4 _).mp u.property), rfl⟩
      refine ⟨⟨⟨y,hs _ (rotate_norm x u)⟩,a.symm v⟩,Subtype.ext ?_⟩
      have e₀ := congrArg Subtype.val (a.apply_symm_apply v)
      exact e₀
  exact (Nat.card_congr (Equiv.ofBijective t hb)).trans (Complex.card_rootsOfUnity 4)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
