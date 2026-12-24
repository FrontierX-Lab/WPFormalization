import Papers.WP.Proof.External.Classical.ActualRestrictionExtensionH1
import Papers.WP.Proof.AlgebraicGeometry.NativeSheafCechH1Comparison

/-!
# Native degree-one vanishing and arbitrary finite covers

The cover need not be acyclic. The argument only uses a presentation by
an injective additive sheaf and its actual section connecting map.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.NefFoundations.NativeCuts

variable {Y : Scheme.{0}}

/-- If the native H¹ vanishes, every Čech cocycle on a finite open cover
is a coboundary, including covers with non-affine intersections. -/
theorem coboundary_of_nativeH1_zero (F : AdditiveSheaves Y)
    (hz : letI := structureHasExt Y; Subsingleton (F.H 1))
    {n : ℕ} (U : Fin n → Y.Opens) (hc : iSup U = ⊤)
    (c : ∀ j k, F.obj.obj (op (U j ⊓ U k))) (h : IsOpenCoverOneCocycle F U c) :
    ∃ a : ∀ j, F.obj.obj (op (U j)), ∀ j k (W : Y.Opens) (hj : W ≤ U j) (hk : W ≤ U k),
      abRes F hj (a j) - abRes F hk (a k) = abRes F (le_inf hj hk) (c j k) := by
  classical
  let _ := structureHasExt Y
  let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
    (cokernel.condition (Injective.ι F))
  have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι F) }
  let hI : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
  let _ : TopCat.Sheaf.IsFlasque S.X₂ :=
    @additive_sheaf_isFlasque_of_injective _ S.X₂ hI
  obtain ⟨q, s, hq, hd⟩ := exists_quotient_section_representing_open_cover_cocycle
    S.f S.g S.zero U hc c h
  have he : q ∈ (topSectionConnecting S hs).ker := hz.elim _ 0
  rw [topSectionConnecting_ker S hs] at he
  obtain ⟨t, ht⟩ := he
  change S.g.hom.app (op ⊤) t = q at ht
  have hl (j : Fin n) : S.g.hom.app (op (U j)) (s j - abRes S.X₂ le_top t) = 0 := by
    rw [map_sub, app_abRes, hq, ht, sub_self]
  choose a ha using fun j => exists_kernel_section S hs (U j) _ (hl j)
  refine ⟨a, ?_⟩
  intro j k W hj hk
  let : Mono S.f := hs.mono_f
  apply app_injective S.f W
  change S.f.hom.app _ (abRes S.X₁ hj (a j) - abRes S.X₁ hk (a k)) =
    S.f.hom.app _ (abRes S.X₁ (le_inf hj hk) (c j k))
  rw [map_sub, app_abRes, app_abRes, ha j, ha k, map_sub, map_sub, abRes_abRes,
    abRes_abRes, ← hd j k W hj hk]
  abel

/-- Local lifts of a single section through an epimorphism on a compact
scheme can be chosen on a finite cover depending on that section. -/
theorem finite_lifts [CompactSpace Y] {I Q : AdditiveSheaves Y} (p : I ⟶ Q) [Epi p]
    (s : Q.obj.obj (op ⊤)) :
    ∃ (n : ℕ) (V : Fin n → Y.Opens) (t : ∀ j, I.obj.obj (op (V j))),
      iSup V = ⊤ ∧ ∀ j, p.hom.app (op (V j)) (t j) = abRes Q le_top s := by
  classical
  choose U hu hx v hv using fun y : Y =>
    local_lift_at p ⊤ s (show y ∈ (⊤ : Y.Opens) by trivial)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun y : Y => (U y : Set Y))
    (fun y => (U y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y, hx y⟩)
  let e := (Fintype.equivFin T).symm
  refine ⟨_, fun j => U (e j), fun j => v (e j), eq_top_iff.mpr ?_, fun j => hv (e j)⟩
  intro z _
  obtain ⟨y, hy, hz⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ z))
  obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
  exact Opens.mem_iSup.mpr ⟨j, by rw [hj]; exact hz⟩

end WP.NefFoundations.NativeCuts
