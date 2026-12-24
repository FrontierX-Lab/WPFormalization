import Papers.WP.Proof.Local.CutTree.WallAdjacency
import Papers.WP.Proof.Geometry.ActualFiniteCutSideStabilizer
import Papers.WP.Proof.Local.T0.ClassicalFuchsian

/-! The true deck action on the native dual tree preserves adjacent edges.
A shared wall has its actual primitive cyclic stabilizer and no inversion. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise Classical

namespace WP.V5.Local.CutTree
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.RootedHolonomy.PositiveFrame
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicGaussBonnet

variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

def moveWall (g : Deck Gamma) (L : LiftedWall Gamma cut) : LiftedWall Gamma cut :=
  ⟨(fun z : ℍ => (g : PSL2) • z) '' L.val, by
    obtain ⟨i,d,hL⟩ := L.property
    refine ⟨i,g*d,?_⟩
    rw [hL,Set.image_image]
    simp only [mul_smul, Subgroup.coe_mul]⟩

theorem moveWall_frontier (g : Deck Gamma) (L : LiftedWall Gamma cut)
    {c : Vertex Gamma cut} (h : L.val ⊆ frontier (componentRegion Gamma cut c)) :
    (moveWall Gamma cut g L).val ⊆
      frontier (componentRegion Gamma cut (componentAction Gamma cut g c)) := by
  let E : ℍ ≃ₜ ℍ := Homeomorph.smul (g : PSL2)
  have he := E.image_frontier (componentRegion Gamma cut c)
  rw [componentRegion_move]
  change E '' L.val ⊆ frontier (E '' componentRegion Gamma cut c)
  rw [← he]
  exact image_mono h

theorem native_dualGraph_adj_equivariant (g : Deck Gamma) (c d : Vertex Gamma cut) :
    (dualGraph Gamma cut).Adj (componentAction Gamma cut g c) (componentAction Gamma cut g d) ↔
      (dualGraph Gamma cut).Adj c d := by
  have hm (η : Deck Gamma) {a b : Vertex Gamma cut} :
      (dualGraph Gamma cut).Adj a b →
        (dualGraph Gamma cut).Adj (componentAction Gamma cut η a) (componentAction Gamma cut η b) := by
    rintro ⟨hne,L,ha,hb⟩
    exact ⟨fun he => hne ((componentAction Gamma cut η).injective he),
      moveWall Gamma cut η L, moveWall_frontier Gamma cut η L ha,
      moveWall_frontier Gamma cut η L hb⟩
  refine ⟨fun h => ?_,hm g⟩
  have hh := hm g⁻¹ h
  change (dualGraph Gamma cut).Adj (g⁻¹ • (g • c)) (g⁻¹ • (g • d)) at hh
  simpa only [inv_smul_smul] using hh

theorem mem_wallStabilizer_iff_move (L : LiftedWall Gamma cut) (g : Deck Gamma) :
    g ∈ wallStabilizer Gamma cut L ↔ moveWall Gamma cut g L = L := by
  change (fun z : ℍ => (g : PSL2) • z) '' L.val = L.val ↔ _
  exact ⟨fun h => Subtype.ext h,congrArg Subtype.val⟩

theorem deck_preserving_line_frame (P : SL(2,ℝ)) (g : Deck Gamma)
    (hLine : ∀ t : ℝ, (g : PSL2) • conjugateAxis P t ∈ range (conjugateAxis P)) :
    ∃ M : SL(2,ℝ), M 0 1 = 0 ∧ M 1 0 = 0 ∧
      ∀ z : ℍ, (g : PSL2) • z = P • (M • (P⁻¹ • z)) := by
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (g : PSL2)
  let M : SL(2,ℝ) := P⁻¹ * A * P
  have hG (z : ℍ) : (g : PSL2) • z = A • z := by
    rw [← hA]
    rfl
  have hAct (z : ℍ) : (g : PSL2) • z = P • (M • (P⁻¹ • z)) := by
    rw [hG]
    simp only [M,mul_smul,smul_inv_smul]
  have hm (t : ℝ) : M • axis t ∈ range axis := by
    obtain ⟨s,hs⟩ := hLine t
    refine ⟨s,?_⟩
    have he := congrArg (fun z : ℍ => P⁻¹ • z) hs
    rw [hG] at he
    simpa only [M,conjugateAxis,mul_smul,inv_smul_smul] using he
  let := WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree
    Gamma.val.group Gamma.property.2
  have hTraceA : 2 ≤ |Matrix.trace A.val| := by
    apply abs_trace_ge_two_of_free Gamma.val.group A
    change (A : PSL2) ∈ Gamma.val.group
    rw [hA]
    exact g.property
  have hTrace : 2 ≤ |Matrix.trace M.val| := by
    have he : Matrix.trace M.val = Matrix.trace A.val := by
      simpa only [M,inv_inv] using trace_conjugate A P⁻¹
    rwa [he]
  obtain ⟨h0,h1⟩ := offDiagonal_zero_of_diameter M hTrace (diameter_of_axis_range M hm)
  exact ⟨M,h0,h1,hAct⟩

private theorem wall_stabilizer_frame (L : LiftedWall Gamma cut) (P : SL(2,ℝ))
    (hP : L.val = range (conjugateAxis P)) (g : Deck Gamma)
    (hg : g ∈ wallStabilizer Gamma cut L) :
    ∃ M : SL(2,ℝ), M 0 1 = 0 ∧ M 1 0 = 0 ∧
      ∀ z : ℍ, (g : PSL2) • z = P • (M • (P⁻¹ • z)) := by
  have hBoth : (fun z : ℍ => (g : PSL2) • z) '' L.val = L.val :=
    congrArg Subtype.val ((mem_wallStabilizer_iff_move Gamma cut L g).mp hg)
  apply deck_preserving_line_frame Gamma P g
  intro t
  exact hP ▸ (hBoth ▸ mem_image_of_mem _ (hP.symm ▸ mem_range_self t))

private theorem wall_stabilizer_axis_shift (L : LiftedWall Gamma cut) (P : SL(2,ℝ))
    (hP : L.val = range (conjugateAxis P)) (g : Deck Gamma)
    (hg : g ∈ wallStabilizer Gamma cut L) :
    ∃ r : ℝ, ∀ t : ℝ, (g : PSL2) • conjugateAxis P t = conjugateAxis P (t+r) := by
  obtain ⟨M,h0,h1,hM⟩ := wall_stabilizer_frame Gamma cut L P hP g hg
  refine ⟨Real.log (M 0 0 ^ 2),fun t => ?_⟩
  rw [hM]
  simp only [conjugateAxis, inv_smul_smul, smul_axis_of_offDiagonal_zero M h0 h1]

theorem wall_stabilizer_preserves_sign (L : LiftedWall Gamma cut) (g : Deck Gamma)
    (hg : g ∈ wallStabilizer Gamma cut L) {y : ℍ} (hy : y ∉ L.val) :
    (0 < wallValue Gamma cut L ((g : PSL2) • y) ↔ 0 < wallValue Gamma cut L y) := by
  obtain ⟨a,ha,hA⟩ := native_lifted_wall_isLine Gamma cut L
  obtain ⟨P,hP⟩ := WP.V5.Stage1.FirstExteriorArc.exists_frame_range a ha
  have hL := hA.symm.trans hP
  obtain ⟨M,h0,h1,hM⟩ := wall_stabilizer_frame Gamma cut L P hL g hg
  have hdet : M 0 0 * M 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, h0, h1, zero_mul, sub_zero] using M.property
  have hd : M 1 1 ≠ 0 := by intro he; rw [he,mul_zero] at hdet; norm_num at hdet
  have hre (v : ℍ) : (M • v).re = v.re / (M 1 1)^2 := by
    rw [specialLinear_smul_re]
    simp only [h0,h1,zero_mul,mul_zero,add_zero,zero_add,zero_pow (by norm_num : 2 ≠ 0)]
    congr 1
    calc
      M 0 0 * v.re * M 1 1 = (M 0 0 * M 1 1) * v.re := by ring
      _ = v.re := by rw [hdet,one_mul]
  have hf : (P⁻¹ • ((g : PSL2) • y)).re = (P⁻¹ • y).re / (M 1 1)^2 := by
    rw [hM,inv_smul_smul,hre]
  let f := boundaryAxisAffine P
  have hyf : f (klein y) ≠ 0 := fun he => hy (hL.symm ▸ (boundaryAxisAffine_zero_iff P y).mp he)
  have hn (z : ℍ) (hz : f (klein z) ≠ 0) : wallValue Gamma cut L z ≠ 0 := by
    intro he
    apply hz
    exact (boundaryAxisAffine_zero_iff P z).mpr (hL ▸ (wallValue_eq_zero_iff Gamma cut L z).mp he)
  rcases lt_or_gt_of_ne hyf with hyN | hyP
  · have hyG : f (klein ((g : PSL2) • y)) < 0 := by
      apply (boundaryAffine_neg_iff P _).mpr
      rw [hf]
      exact div_neg_of_neg_of_pos ((boundaryAffine_neg_iff P _).mp hyN) (sq_pos_of_ne_zero hd)
    rcases same_strict_sign (affine_open_side_preconnected f)
      (wallValue Gamma cut L) (wallValue_continuous Gamma cut L).continuousOn
      (fun z hz => hn z (ne_of_lt hz)) _ _ hyG hyN with h | h
    · exact iff_of_true h.1 h.2
    · exact iff_of_false h.1.not_gt h.2.not_gt
  · have hyG : 0 < f (klein ((g : PSL2) • y)) := by
      apply (boundaryAffine_pos_iff P _).mpr
      rw [hf]
      exact div_pos ((boundaryAffine_pos_iff P _).mp hyP) (sq_pos_of_ne_zero hd)
    have hSet : {z : ℍ | 0 < f (klein z)} = {z : ℍ | (-f) (klein z) < 0} := by
      ext z
      simp only [mem_ofPred_eq,ContinuousAffineMap.neg_apply,neg_lt_zero]
    have hpre : IsPreconnected {z : ℍ | 0 < f (klein z)} :=
      hSet.symm ▸ affine_open_side_preconnected (-f)
    rcases same_strict_sign hpre (wallValue Gamma cut L)
      (wallValue_continuous Gamma cut L).continuousOn
      (fun z hz => hn z (ne_of_gt hz)) _ _ hyG hyP with h | h
    · exact iff_of_true h.1 h.2
    · exact iff_of_false h.1.not_gt h.2.not_gt

theorem primitive_lift_generator_mem_wallStabilizer (L : LiftedWall Gamma cut)
    (i : Fin m) (d : Deck Gamma)
    (hL : L.val = (fun z : ℍ => (d : PSL2) • z) '' range (cut i).axis) :
    d * (cut i).deck * d⁻¹ ∈ wallStabilizer Gamma cut L := by
  let b := d * (cut i).deck * d⁻¹
  let a (t : ℝ) := (d : PSL2) • (cut i).axis t
  have hLine : L.val = range a := by
    rw [hL,← Set.range_comp]
    rfl
  have hStep (t : ℝ) : (b : PSL2) • a t = a (t+(cut i).period) := by
    simp only [b,a,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,(cut i).translates]
  apply (mem_wallStabilizer_iff_move Gamma cut L b).mpr
  apply Subtype.ext
  change (fun z : ℍ => (b : PSL2) • z) '' L.val = L.val
  rw [hLine,← Set.range_comp]
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨t+(cut i).period,(hStep t).symm⟩
  · rintro _ ⟨t,rfl⟩
    refine ⟨t-(cut i).period,?_⟩
    change (b : PSL2) • a (t-(cut i).period) = a t
    rw [hStep,sub_add_cancel]

theorem wallStabilizer_eq_primitive_zpowers (L : LiftedWall Gamma cut)
    (i : Fin m) (d : Deck Gamma)
    (hL : L.val = (fun z : ℍ => (d : PSL2) • z) '' range (cut i).axis) :
    wallStabilizer Gamma cut L = Subgroup.zpowers (d * (cut i).deck * d⁻¹) := by
  let b := d * (cut i).deck * d⁻¹
  have hb := primitive_lift_generator_mem_wallStabilizer Gamma cut L i d hL
  have hbp : ∀ a : Deck Gamma, ∀ n : ℕ, 2 ≤ n → a^n ≠ b := by
    intro a n hn he
    apply (cut i).primitive (d⁻¹*a*d) n hn
    calc
      _ = d⁻¹ * a^n * d := by simpa only [inv_inv] using (conj_pow (i := n) (a := d⁻¹) (b := a))
      _ = (cut i).deck := by rw [he]; dsimp [b]; group
  have hbne : (b : PSL2) ≠ 1 := by
    intro he
    have ha : ((cut i).deck : PSL2) = 1 := by
      have h := congrArg (fun a : PSL2 => (d : PSL2)⁻¹ * a * d) he
      simpa [b,mul_assoc] using h
    have ht := (cut i).translates 0
    rw [ha,one_smul,zero_add] at ht
    exact (cut i).period_pos.ne' ((cut i).isometry.injective ht).symm
  let := WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree
    Gamma.val.group Gamma.property.2
  obtain ⟨η,hη,_,hcentral⟩ := WP.V5.ClassicalFuchsian.exists_cyclic_centralizer
    Gamma.val.group (b : PSL2) b.property hbne
  let c : Deck Gamma := ⟨η,hη⟩
  have hbPow : ∃ n : ℤ, b = c ^ n := by
    obtain ⟨n,hn⟩ := (hcentral b b.property).mp (Commute.refl _)
    exact ⟨n,Subtype.ext hn.symm⟩
  have hbc : Subgroup.zpowers (b : Deck Gamma) = Subgroup.zpowers c := by
    obtain ⟨n,hn⟩ := hbPow
    rcases WP.Geometry.HyperbolicModel.FreeLoops.eq_or_inv_of_primitive_zpow c b hbp n hn with h|h
    · rw [h]
    · rw [h,Subgroup.zpowers_inv]
  obtain ⟨a,ha,hA⟩ := native_lifted_wall_isLine Gamma cut L
  obtain ⟨P,hP⟩ := WP.V5.Stage1.FirstExteriorArc.exists_frame_range a ha
  have hFrame := hA.symm.trans hP
  apply le_antisymm ?_ (Subgroup.zpowers_le.mpr hb)
  intro g hg
  obtain ⟨r,hr⟩ := wall_stabilizer_axis_shift Gamma cut L P hFrame g hg
  obtain ⟨s,hs⟩ := wall_stabilizer_axis_shift Gamma cut L P hFrame b hb
  have hcomm : Commute (b : PSL2) (g : PSL2) := by
    change (b : PSL2) * (g : PSL2) = (g : PSL2) * (b : PSL2)
    have hh : b*g = g*b := by
      apply IsCancelSMul.right_cancel _ _ (conjugateAxis P 0)
      change ((b : PSL2) * (g : PSL2)) • conjugateAxis P 0 =
        ((g : PSL2) * (b : PSL2)) • conjugateAxis P 0
      simp only [mul_smul,hr,hs]
      congr 1
      ring
    exact congrArg Subtype.val hh
  obtain ⟨k,hk⟩ := (hcentral g g.property).mp hcomm
  rw [hbc]
  exact ⟨k,Subtype.ext hk⟩

end WP.V5.Local.CutTree
