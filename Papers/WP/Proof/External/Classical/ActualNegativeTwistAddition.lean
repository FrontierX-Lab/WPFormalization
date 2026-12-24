import Papers.WP.Proof.External.Classical.ActualFramedPowerBilinear
import Papers.WP.Proof.Geometry.ActualModuleHomSheafFramedAffineIsomorphism
import Papers.WP.Proof.Geometry.ActualModuleHomSheafCurryingIso

/-! Addition of exponents for genuine inverse twists of arbitrary scheme modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves

namespace WP.NefFoundations.NativeCuts

variable {X : Scheme.{0}} (L : X.Modules) {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

local notation "P" => columnPower L O F
local notation "E" => actualFramedLinePower_overFrame L O F

local notation "μ" => powerBilinear L O F
private abbrev μr (d e : ℕ) {U V : X.Opens} (h : V ≤ U)
    (s : Γ(P d, U)) (t : Γ(P e, U)) := powerBilinear_res L O F d e h s t

set_option maxHeartbeats 1800000 in
-- Identify the restricted generator and both multiplications in the same frame.
/-- Multiplying by the frame generator of a power is bijective on all subopens. -/
theorem powerBilinear_generator_bijective {i : ι} {U V : X.Opens}
    (h : U ≤ O i) (k : V ≤ U) (d e : ℕ) :
    let a := (actualOpenFrameSections (E d i) h).symm 1
    Function.Bijective (fun t : Γ(P e, V) =>
      μ d e V ((P d).presheaf.map (homOfLE k).op a) t) := by
  let a := (actualOpenFrameSections (E d i) h).symm 1
  let s := (P d).presheaf.map (homOfLE k).op a
  have hs : actualOpenFrameSections (E d i) (k.trans h) s = 1 := by
    refine (actualOpenFrameSections_restrict (E d i) h k a).trans ?_
    rw [show actualOpenFrameSections (E d i) h a = 1 from
      (actualOpenFrameSections (E d i) h).apply_symm_apply _, map_one]
  let B := actualOpenFrameSections (E e i) (k.trans h)
  let C := actualOpenFrameSections (E (d + e) i) (k.trans h)
  have hc (t : Γ(P e, V)) : C (μ d e V s t) = B t := by
    refine (powerBilinear_frame L O F (k.trans h) d e s t).trans ?_
    rw [hs, one_mul]
  constructor
  · intro t v htv
    apply B.injective
    rw [← hc, ← hc, show μ d e V s t = μ d e V s v from htv]
  · intro z
    refine ⟨B.symm (C z), C.injective ?_⟩
    exact (hc _).trans (B.apply_symm_apply _)

set_option maxRecDepth 3100 in
set_option maxHeartbeats 2850000 in
-- Use all subopens of the original frames as a basis for the Hom sheaves.
/-- Negative twists add on every module, including torsion modules and
closed direct images. The comparison is induced by section multiplication. -/
def negativeTwist_add (hO : iSup O = ⊤) (N : X.Modules) (d e : ℕ) :
    negativeTwist L N O F (d + e) ≅ negativeTwist L (negativeTwist L N O F e) O F d := by
  let I := {p : ι × X.Opens // p.2 ≤ O p.1}
  let U (k : I) := k.val.2
  have hBasis : Opens.IsBasis (Set.range U) := by
    rw [Opens.isBasis_iff_nbhd]
    intro W x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
    exact ⟨W ⊓ O i, ⟨⟨(i, W ⊓ O i), inf_le_right⟩, rfl⟩, ⟨hx, hi⟩, inf_le_left⟩
  let f (k : I) := actualOpenFrame_restrict k.property (E d k.val.1)
  let a (k : I) := (actualOpenFrameSections (E d k.val.1) k.property).symm 1
  let c := actualBilinearSectionCurry X (P d) (P e) (P (d + e)) N (μ d e) (μr L O F d e)
  have hm (k : I) : IsIso (actualBilinearSectionLeft X (P d) (P e) (P (d + e))
      (μ d e) (μr L O F d e) (U k) (a k)) := by
    let W (V : (U k).toScheme.Opens) := V
    have hW : Opens.IsBasis (Set.range W) := by
      rw [Opens.isBasis_iff_nbhd]
      intro V x hx
      exact ⟨V, ⟨V, rfl⟩, hx, le_rfl⟩
    apply actualBilinearSectionLeft_isIso_of_openRefinement X (P d) (P e) (P (d + e))
      (μ d e) (μr L O F d e) (U k) (a k) W hW
    intro j
    exact powerBilinear_generator_bijective L O F k.property ((U k).ι_image_le (W j)) d e
  let : IsIso c := actualBilinearSectionCurry_isIso_of_basis X (P d) (P e) (P (d + e)) N
    (μ d e) (μr L O F d e) U hBasis f hm
  exact asIso c

end WP.NefFoundations.NativeCuts
