import Papers.WP.Proof.External.Classical.ActualFiniteCoverCoboundariesOfNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleCechNativeH1

/-!
# Vanishing of first cohomology descends through a direct image

Use a finite cover chosen for one section on the target. Its differences
form a cocycle on the inverse-image opens, where H¹ vanishing corrects
them. No affine or quasi-coherent condition on the direct image is used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.NefFoundations.NativeCuts

variable {X Y : Scheme.{0}} (f : Y ⟶ X) (F : AdditiveSheaves Y)

private abbrev G := (TopCat.Sheaf.pushforward AddCommGrpCat f.base).obj F

private theorem inverse_cocycle {n : ℕ} (U : Fin n → X.Opens)
    (c : ∀ i j, (G f F).obj.obj (op (U i ⊓ U j)))
    (hc : IsOpenCoverOneCocycle (G f F) U c) :
    IsOpenCoverOneCocycle F (fun j => f ⁻¹ᵁ U j) c := by
  intro i j k W hi hj hk
  let V := U i ⊓ (U j ⊓ U k)
  have h := hc i j k V inf_le_left (inf_le_right.trans inf_le_left)
    (inf_le_right.trans inf_le_right)
  have hw : W ≤ f ⁻¹ᵁ V := le_inf hi (le_inf hj hk)
  have he := congrArg (abRes F hw) h
  change abRes F hw (abRes F _ (c i j) + abRes F _ (c j k)) =
    abRes F hw (abRes F _ (c i k)) at he
  rw [map_add, abRes_abRes, abRes_abRes, abRes_abRes] at he
  exact he

/-- Direct-image native H¹ is zero whenever native H¹ vanishes on the
source, for any morphism into a compact target. -/
theorem directImage_nativeH1_zero [CompactSpace X]
    (hz : letI := structureHasExt Y; Subsingleton (F.H 1)) :
    letI := structureHasExt X
    Subsingleton ((G f F).H 1) := by
  classical
  let _ := structureHasExt X
  let S := ShortComplex.mk (Injective.ι (G f F)) (cokernel.π (Injective.ι (G f F)))
    (cokernel.condition (Injective.ι (G f F)))
  have h : S.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι (G f F)) }
  let : Mono S.f := h.mono_f
  let : Epi S.g := h.epi_g
  apply subsingleton_H1_of_global_surjective S h
  intro q
  obtain ⟨n, U, s, hu, hs⟩ := finite_lifts S.g q
  have hd (i j : Fin n) : S.g.hom.app (op (U i ⊓ U j))
      (abRes S.X₂ inf_le_left (s i) - abRes S.X₂ inf_le_right (s j)) = 0 := by
    rw [map_sub, app_abRes, app_abRes, hs i, hs j, abRes_abRes, abRes_abRes, sub_self]
  choose c hc using fun i j => exists_kernel_section S h _ _ (hd i j)
  have diff (i j : Fin n) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) :
      S.f.hom.app (op W) (abRes S.X₁ (le_inf hi hj) (c i j)) =
        abRes S.X₂ hi (s i) - abRes S.X₂ hj (s j) := by
    rw [app_abRes, hc i j, map_sub, abRes_abRes, abRes_abRes]
  have cocycle : IsOpenCoverOneCocycle S.X₁ U c := by
    intro i j k W hi hj hk
    apply app_injective S.f W
    rw [map_add, diff i j W hi hj, diff j k W hj hk, diff i k W hi hk]
    abel
  obtain ⟨a, ha⟩ := coboundary_of_nativeH1_zero F hz (fun i => f ⁻¹ᵁ U i)
    (f.iSup_preimage_eq_top hu) c (inverse_cocycle f F U c cocycle)
  let v (i : Fin n) := s i - S.f.hom.app (op (U i)) (a i)
  have compat : TopCat.Presheaf.IsCompatible S.X₂.obj U v := by
    intro i j
    let W := U i ⊓ U j
    have he := ha i j (f ⁻¹ᵁ W) (fun _ hz => hz.1) (fun _ hz => hz.2)
    change abRes S.X₁ (inf_le_left : W ≤ U i) (a i) - abRes S.X₁ inf_le_right (a j) =
      abRes S.X₁ (le_inf inf_le_left inf_le_right) (c i j) at he
    have hm := congrArg (S.f.hom.app (op W)) he
    rw [map_sub, diff i j W inf_le_left inf_le_right] at hm
    change abRes S.X₂ (inf_le_left : W ≤ U i) (v i) = abRes S.X₂ inf_le_right (v j)
    unfold v
    rw [map_sub, map_sub, ← app_abRes, ← app_abRes]
    exact sub_eq_sub_iff_sub_eq_sub.mp hm.symm
  obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' S.X₂ U ⊤
    (fun _ => homOfLE le_top) hu.ge v compat
  change ∀ i, abRes S.X₂ le_top t = v i at ht
  refine ⟨t, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext S.X₃.property
  intro x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hu.ge hx)
  refine ⟨U i, le_top, hi, ?_⟩
  have hw : S.g.hom.app (op (U i)) (S.f.hom.app (op (U i)) (a i)) = 0 :=
    congrArg (fun b => b.hom.app (op (U i)) (a i)) S.zero
  change abRes S.X₃ le_top (S.g.hom.app (op ⊤) t) = abRes S.X₃ le_top q
  rw [← app_abRes, ht i]
  unfold v
  rw [map_sub, hs i, hw, sub_zero]

/-- The same statement for native cohomology over the original ground. -/
theorem pushforward_module_nativeH1_zero [CompactSpace X] {K : Type} [Field K]
    (q : X ⟶ Spec (CommRingCat.of K)) (M : Y.Modules)
    (hz : Subsingleton (actualNativeAffineModuleCohomology (f ≫ q) M 1)) :
    Subsingleton (actualNativeAffineModuleCohomology q ((Scheme.Modules.pushforward f).obj M) 1) :=
  directImage_nativeH1_zero f ((SheafOfModules.toSheaf Y.ringCatSheaf).obj M) hz

end WP.NefFoundations.NativeCuts
