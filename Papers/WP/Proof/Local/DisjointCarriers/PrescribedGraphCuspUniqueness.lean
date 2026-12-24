import Papers.WP.Proof.Local.CutTree.Classical
import Papers.WP.Proof.Local.ParabolicCut.Ellipticity
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledParabolicGeneration

/-! A true ambient parabolic fixes a unique chamber of a finite
simple geodesic cut. The actual edge stabilizers are axial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 550000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ParabolicCut
open WP.V5.Stage1.CyclicUnfold (matrix_parabolic_abs_trace)
open WP.V5.Local.ConformalWitness.CuspDiskFamily (isParabolicPSL_ne_one)

private theorem parabolic_not_isAxial {g : PSL2} (h : IsParabolicPSL g) : ¬ IsAxial g := by
  obtain ⟨A,rfl,hA⟩ := h
  exact fun ha => (not_lt_of_ge (matrix_parabolic_abs_trace A hA).le) ((isAxial_mk_iff A).mp ha)

private theorem axial_zpow_of_nonzero {g : PSL2} (h : IsAxial g) (k : ℤ) (hk : k ≠ 0) :
    IsAxial (g ^ k) := by
  obtain ⟨a,ha,L,hL,hShift⟩ := h
  have hShiftK := psl_zpow_smul_axis g a L hShift k
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have hkR : (k : ℝ) < 0 := by exact_mod_cast hneg
    let b (t : ℝ) := a (-t)
    have hIso : Isometry b := ha.comp (isometry_neg : Isometry fun t : ℝ => -t)
    refine ⟨b,hIso,-((k : ℝ)*L),neg_pos.mpr (mul_neg_of_neg_of_pos hkR hL),fun t => ?_⟩
    change g ^ k • a (-t) = a (-(t + -((k : ℝ)*L)))
    rw [hShiftK]
    congr 1
    ring
  · have hkR : 0 < (k : ℝ) := by exact_mod_cast hpos
    exact ⟨a,ha,(k : ℝ)*L,mul_pos hkR hL,hShiftK⟩

/-- The unique chamber of a parabolic is determined by its original
deck action. Two fixed chambers would fix an edge of the actual dual
tree, whose stabilizer has only nontrivial axial elements. -/
theorem parabolic_fixes_unique_native_component
    (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ) (hs : IsSimpleCut Γ cut)
    (g : Deck Γ) (hg : IsParabolicPSL (g : PSL2)) :
    ∃! c : Vertex Γ cut, componentAction Γ cut g c = c := by
  have hNonidentity : g ≠ 1 := fun h =>
    isParabolicPSL_ne_one hg (congrArg Subtype.val h)
  have hTrace : ∃ A : SL(2, ℝ), (QuotientGroup.mk A : PSL2) = (g : PSL2) ∧
      |Matrix.trace A.val| = 2 := by
    obtain ⟨A,hA,hPar⟩ := hg
    exact ⟨A,hA,matrix_parabolic_abs_trace A hPar⟩
  obtain ⟨c,hc⟩ := parabolic_fixes_component Γ cut g hNonidentity hTrace
  refine ⟨c,hc,?_⟩
  intro d hd
  by_contra hne
  obtain ⟨hTree,hAdj,_,hEdges,_⟩ := Classical.dual_cut_tree Γ cut hs
  let T := dualGraph Γ cut
  let E : T ≃g T := ⟨componentAction Γ cut g,fun {p q} => hAdj g p q⟩
  let K := {v : Vertex Γ cut | E v = v}
  have : Nontrivial K :=
    ⟨⟨⟨d,hd⟩,⟨c,hc⟩,fun h => hne (congrArg Subtype.val h)⟩⟩
  have hC : (T.induce K).Connected := TreeActions.connected_fixed_vertices T hTree E ⟨c,hc⟩
  obtain ⟨v,hv⟩ := hC.preconnected.exists_adj_of_nontrivial (⟨c,hc⟩ : K)
  obtain ⟨e,a,hE⟩ := hEdges c v.val hv
  have hMem : g ∈ edgeStabilizer Γ cut c v.val := ⟨hc,v.property⟩
  rw [hE] at hMem
  obtain ⟨k,hk⟩ := hMem
  change (a * (cut e).deck * a⁻¹) ^ k = g at hk
  have hNZ : k ≠ 0 := by
    rintro rfl
    rw [zpow_zero] at hk
    exact hNonidentity hk.symm
  let b : PSL2 := (a : PSL2) * ((cut e).deck : PSL2) * (a : PSL2)⁻¹
  let β (t : ℝ) := (a : PSL2) • (cut e).axis t
  have hShift (t : ℝ) : b • β t = β (t+(cut e).period) := by
    simp only [b,β,mul_smul,inv_smul_smul,(cut e).translates]
  have hAxis : IsAxial b :=
    ⟨β,(isometry_smul ℍ (a : PSL2)).comp (cut e).isometry,
      (cut e).period,(cut e).period_pos,hShift⟩
  have hPower : b ^ k = (g : PSL2) := congrArg Subtype.val hk
  exact parabolic_not_isAxial hg (hPower ▸ axial_zpow_of_nonzero hAxis k hNZ)

end WP.V5.Local.CutTree
