import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAffinePushforward
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneQuasicoherentDualCriterion

/-! Surjectivity on a proper curve from the actual dual obstruction
of a quasicoherent kernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

variable {X Y : Scheme.{0}} {U : X.Opens}

open WP.Geometry.SectionConormal WP.Geometry.Prestable WP.Geometry.ModuleHomSheaf
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

variable {M N : X.Modules} (p : M ⟶ N)

theorem kernel_at (W : X.Opens) (s : Γ(M, W)) (hs : p.app W s = 0) :
    ∃ t : Γ(kernel p, W), (kernel.ι p).app W t = s := by
  let F := sections W
  let e := PreservesKernel.iso F p ≪≫ ModuleCat.kernelIsoKer (F.map p)
  have h : e.hom ≫ ModuleCat.ofHom (F.map p).hom.ker.subtype = F.map (kernel.ι p) := by
    simp only [e, Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
  let z : (F.map p).hom.ker := ⟨s, hs⟩
  refine ⟨e.inv z, ?_⟩
  change F.map (kernel.ι p) (e.inv z) = _
  rw [← h, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

theorem kernel_zero (W : X.Opens) (s : Γ(kernel p, W)) :
    p.app W ((kernel.ι p).app W s) = 0 := by
  have h := congrArg (fun d : kernel p ⟶ N => d.app W s) (kernel.condition p)
  exact h

variable {K : Type} [Field K] (q : X ⟶ Spec (CommRingCat.of K))

private abbrev G (T : X.Modules) := (affineGroundModuleSheafFunctor q).obj T

private theorem correct {W : X.Opens} (s : Γ(M, W)) (t : Γ(kernel p, W))
    (u : Γ(N, ⊤)) (h : p.app W s = openModuleRestriction N le_top u) :
    p.app W (s - (kernel.ι p).app W t) = openModuleRestriction N le_top u := by
  rw [map_sub, kernel_zero, sub_zero, h]

private theorem app_nat {W T : X.Opens} (i : T ≤ W) (z : Γ(M, W)) :
    p.app T (openModuleRestriction M i z) = openModuleRestriction N i (p.app W z) :=
  PresheafOfModules.naturality_apply p.val (homOfLE i).op z

set_option maxHeartbeats 1500000 in
-- Correct the two local lifts by a difference in the kernel and glue.
theorem lift_two (V : Bool → X.Opens) (hc : iSup V = ⊤)
    (hs : ∀ i, Function.Surjective (p.app (V i)))
    (hd : Function.Surjective (actualTwoOpenDifference (G q (kernel p)) V)) :
    Function.Surjective (p.app ⊤) := by
  intro z
  obtain ⟨a,ha⟩ := hs false (openModuleRestriction N le_top z)
  obtain ⟨b,hb⟩ := hs true (openModuleRestriction N le_top z)
  let W := V false ⊓ V true
  let i : W ≤ V false := inf_le_left
  let j : W ≤ V true := inf_le_right
  obtain ⟨v,hv⟩ := kernel_at p W
    (openModuleRestriction M j b - openModuleRestriction M i a) (by
      rw [map_sub, app_nat, app_nat, ha, hb, ← openModuleRestriction_trans,
        ← openModuleRestriction_trans, sub_self])
  obtain ⟨⟨c,d⟩,h⟩ := hd v
  change openModuleRestriction (kernel p) j d - openModuleRestriction (kernel p) i c = v at h
  let l := a - (kernel.ι p).app (V false) c
  let r := b - (kernel.ι p).app (V true) d
  have hr : actualTwoOpenDifference (G q M) V (l,r) = 0 := by
    change openModuleRestriction M j (b - _) - openModuleRestriction M i (a - _) = 0
    rw [map_sub, map_sub, ← app_nat, ← app_nat, sub_sub_sub_comm, ← map_sub, h, hv, sub_self]
  obtain ⟨x,hx,hy⟩ := exists_topSection_of_actualTwoOpenDifference_zero (G q M) V hc hr
  change openModuleRestriction M le_top x = l at hx
  change openModuleRestriction M le_top x = r at hy
  refine ⟨x,(G q N).eq_of_locally_eq' V ⊤ (fun _ => homOfLE le_top) hc.ge _ _ ?_⟩
  intro w
  change openModuleRestriction N (le_top : V w ≤ ⊤) (p.app ⊤ x) =
    openModuleRestriction N _ z
  rw [← app_nat]
  cases w
  · rw [hx]
    exact correct p a c z ha
  · rw [hy]
    exact correct p b d z hb

variable [X.IsSeparated] [IsReduced X] [IsAlgClosed K] [CharZero K]
    [M.IsQuasicoherent] [N.IsQuasicoherent]

set_option maxHeartbeats 1200000 in
-- Compute native cohomology in the two affine preimages of the ordinary line.
theorem dual_surjective {g : ℕ} (P : PrestableFieldFibre q g)
    (C : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
    (hs : ∀ W, IsAffineOpen W → Function.Surjective (p.app W))
    (h : Subsingleton (HomSection X (kernel p) (actualCanonicalModuleAtlasLine C) ⊤)) :
    Function.Surjective (p.app ⊤) := by
  let _ := kernel_qc p
  have hz := dual_criterion q P C (kernel p) h
  obtain ⟨f,_,hf⟩ := exists_actualNodalCurve_finiteProjectiveLineMap q P
  let V (i : Bool) := f ⁻¹ᵁ (linePolynomialChart K i).opensRange
  have hv : iSup V = ⊤ := f.iSup_preimage_eq_top (lineTwoChartCover K).iSup_opensRange
  have ha (i : Bool) : IsAffineOpen (V i) :=
    (isAffineOpen_opensRange (linePolynomialChart K i)).preimage f
  let l (i : Fin 2) := decide (i = 1)
  have hc : (⨆ i : Fin 2, V (l i)) = ⊤ := by
    apply top_unique
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hv.ge hx)
    cases i
    · exact Opens.mem_iSup.mpr ⟨0,hi⟩
    · exact Opens.mem_iSup.mpr ⟨1,hi⟩
  let e := (actualTwoOpenCechQuotientEquivH1 (G q (kernel p)) V).trans
    (actualAffineModuleCechH1LinearEquivNative q (kernel p) (fun i => V (l i))
      (fun i => ha (l i)) hc)
  exact lift_two p q V hv (fun i => hs _ (ha i))
    (LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp
      ⟨fun _ _ => e.injective (hz.elim _ _)⟩))

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
