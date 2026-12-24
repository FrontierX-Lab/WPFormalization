import Papers.WP.Proof.Local.T0.PSLThinComponents
import Papers.WP.Proof.Local.T0.CyclicPrimitiveWindowBound
import Papers.WP.Proof.Local.BallBorel.DisplacementRoots
import Papers.WP.Proof.Local.AnnularJointBorel.GroupFamily
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer

/-! The lifted thin stabilizer is the whole primitive cyclic group. A
commuting one-parameter flow gives the reverse inclusion without choosing
a global SL lift of the surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.ThinComponents

open WP.V5.Local WP.V5.Local.Representation WP.V5.RootedHolonomy WP.V5.ClassicalFuchsian
open WP.V5.RootedHolonomy.PositiveFrame (project projectInFrame projectInFrame_neg project_neg
  abs_trace_ge_two_of_free)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicCollar (diagonal_val diagonal_add unipotent_zero unipotent_continuous)

variable (Γ : SurfaceGroup)
local instance : IsCancelSMul (Deck Γ) ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree (Deck Γ) Γ.property.2

private theorem generator_mem_component_of_flow (ε : ℝ) (z : ℍ)
    (a : Deck Γ) (ha : a ≠ 1) (hSmall : dist z ((a : PSL2) • z) < ε)
    (M : ℝ → SL(2, ℝ)) (hM : Continuous M) (hZero : M 0 = 1)
    (hComm : ∀ s t, Commute (M s) (M t))
    (P : SL(2, ℝ)) (L : ℝ) (hA : projectInFrame P (M L) = (a : PSL2)) :
    a • z ∈ connectedComponentIn (upstairsThin Γ ε) z := by
  let φ (t : ℝ) : PSL2 := projectInFrame P (M (t * L))
  let F (t : ℝ) : ℍ := φ t • z
  have hProj : Continuous (projectInFrame P) := by
    change Continuous (fun A : SL(2, ℝ) => (QuotientGroup.mk (P * A * P⁻¹) : PSL2))
    exact QuotientGroup.continuous_mk.comp ((continuous_const.mul continuous_id).mul continuous_const)
  have hF : Continuous F := (hProj.comp (hM.comp (continuous_id.mul continuous_const))).smul
    continuous_const
  have hStart : F 0 = z := by
    change projectInFrame P (M (0 * L)) • z = z
    rw [zero_mul, hZero, map_one, one_smul]
  have hStop : F 1 = a • z := by
    change projectInFrame P (M (1 * L)) • z = (a : PSL2) • z
    rw [one_mul, hA]
  have hRange : range F ⊆ upstairsThin Γ ε := by
    rintro _ ⟨t, rfl⟩
    refine ⟨a, ha, ?_⟩
    have hc : Commute (a : PSL2) (φ t) := hA ▸ (hComm L (t * L)).map (projectInFrame P)
    change dist (φ t • z) ((a : PSL2) • (φ t • z)) < _
    rw [← mul_smul, hc.eq, mul_smul, (isometry_smul ℍ (φ t)).dist_eq]
    exact hSmall
  exact (isPreconnected_range hF).subset_connectedComponentIn ⟨0, hStart⟩ hRange ⟨1, hStop⟩

private theorem unipotent_add_eq_mul (s t : ℝ) :
    unipotent (s + t) = unipotent s * unipotent t := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipotent, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- A nontrivial small deck mover preserves the actual connected thin
component at its base lift. The framed continuous flow has constant
displacement under that mover. -/
theorem small_mover_mem_thinDeckStabilizer (ε : ℝ) (z : ℍ)
    (a : Deck Γ) (ha : a ≠ 1) (hSmall : dist z ((a : PSL2) • z) < ε) :
    a ∈ thinDeckStabilizer Γ ε z := by
  apply (mem_thinDeckStabilizer_iff Γ ε z ⟨a, ha, hSmall⟩ a).mpr
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (a : PSL2)
  change project A = (a : PSL2) at hA
  have hAG : project A ∈ Deck Γ := by rw [hA]; exact a.property
  rcases lt_or_eq_of_le (abs_trace_ge_two_of_free (Deck Γ) A hAG) with ht | ht
  · obtain ⟨P, hForm⟩ := normal_form A ht
    have hFrame : projectInFrame P (diagonal (traceLength A)) = (a : PSL2) := by
      change project (P * diagonal (traceLength A) * P⁻¹) = _
      rcases hForm with h | h
      · rwa [h] at hA
      · rwa [h, project_neg] at hA
    apply generator_mem_component_of_flow Γ ε z a ha hSmall diagonal
      WP.V5.Local.AnnularBorel.continuous_physical_diagonal _ _ P (traceLength A) hFrame
    · apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [diagonal_val]
    · intro s t
      change diagonal s * diagonal t = diagonal t * diagonal s
      rw [← diagonal_add, ← diagonal_add, add_comm]
  · obtain ⟨P, s, hForm⟩ := exists_signed_unipotent_frame A ht.symm
    have hp : projectInFrame P (inFrame P A) = (a : PSL2) := by
      change project (P * inFrame P A * P⁻¹) = _
      have h : P * inFrame P A * P⁻¹ = A := by unfold inFrame; group
      rwa [h]
    have hFrame : projectInFrame P (unipotent s) = (a : PSL2) := by
      rcases hForm with h | h
      · rwa [h] at hp
      · rwa [h, projectInFrame_neg] at hp
    apply generator_mem_component_of_flow Γ ε z a ha hSmall unipotent
      unipotent_continuous unipotent_zero _ P s hFrame
    intro s t
    change unipotent s * unipotent t = unipotent t * unipotent s
    rw [← unipotent_add_eq_mul, ← unipotent_add_eq_mul, add_comm]

/-- Each lifted thin component has its entire actual primitive cyclic
stabilizer, for the half-unit displacement threshold or any smaller one. -/
theorem thinDeckStabilizer_eq_primitive_zpowers (ε : ℝ) (hε : ε ≤ 1/2)
    (z : ℍ) (hz : z ∈ upstairsThin Γ ε) :
    ∃ b : Deck Γ, PrimitiveIn (Deck Γ) (b : PSL2) ∧ ¬IsOfFinOrder (b : PSL2) ∧
      thinDeckStabilizer Γ ε z = Subgroup.zpowers b := by
  obtain ⟨a, ha, hSmall⟩ := hz
  have ha' : (a : PSL2) ≠ 1 := fun h => ha (Subtype.ext h)
  obtain ⟨p, hp, _m, _hm, _hPow, hDist⟩ :=
    BallBorel.exists_primitive_power_with_displacement (Deck Γ) Γ.property.2
      (a : PSL2) a.property ha'
  let b : Deck Γ := ⟨p, hp.1⟩
  have hb : b ≠ 1 := fun h => hp.2.1 (congrArg Subtype.val h)
  have hSmallB : dist z ((b : PSL2) • z) < ε := (hDist z).trans_lt hSmall
  have Hb : b ∈ thinDeckStabilizer Γ ε z :=
    small_mover_mem_thinDeckStabilizer Γ ε z b hb hSmallB
  obtain ⟨c, hc, _, hCent⟩ := exists_cyclic_centralizer (Deck Γ) p hp.1 hp.2.1
  let d : Deck Γ := ⟨c, hc⟩
  have hEq := primitive_eq_generator_or_inverse (Deck Γ) hc hp
    ((hCent p hp.1).mp (Commute.refl p))
  have hBD : b = d ∨ b = d⁻¹ := hEq.imp Subtype.ext Subtype.ext
  have hZD : Subgroup.zpowers b = Subgroup.zpowers d := by
    rcases hBD with h | h
    · rw [h]
    · rw [h, Subgroup.zpowers_inv]
  refine ⟨b, hp, ?_, le_antisymm ?_ (Subgroup.zpowers_le.mpr Hb)⟩
  · intro hFin
    obtain ⟨n, hn, hPow⟩ := hFin.exists_pow_eq_one
    exact hb (Γ.property.2 b n hn (Subtype.ext (by simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using hPow)))
  · intro g hg
    have hComm := commute_of_thinDeckStabilizer_mem Γ ε hε z b hb hSmallB g hg
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp ((hCent (g : PSL2) g.property).mp hComm)
    rw [hZD]
    exact ⟨n, Subtype.ext (by simpa only [Subgroup.coe_zpow] using hn)⟩

/-- All loops in the same genuine thin component have monodromy in the
one actual primitive cyclic subgroup based at its chosen original lift. -/
theorem original_thin_component_cyclic_monodromy (ε : ℝ) (hε : ε ≤ 1/2)
    (z : ℍ) (hz : z ∈ upstairsThin Γ ε) :
    ∃ b : Deck Γ, PrimitiveIn (Deck Γ) (b : PSL2) ∧
      thinDeckStabilizer Γ ε z = Subgroup.zpowers b ∧
      ∀ p : Path (projection Γ z) (projection Γ z),
        (∀ t, p t ∈ connectedComponentIn (thinLocus Γ ε) (projection Γ z)) →
        let cover := ConformalWitness.CompactTopology.projection_isQuotientCoveringMap Γ
        ((cover.fundamentalGroupEquiv ⟨z, rfl⟩) (FundamentalGroup.fromPath ⟦p⟧)).unop ∈
          Subgroup.zpowers b := by
  obtain ⟨b, hb, _, he⟩ := thinDeckStabilizer_eq_primitive_zpowers Γ ε hε z hz
  refine ⟨b, hb, he, ?_⟩
  intro p hp
  rw [← he]
  exact thin_loop_monodromy_mem_stabilizer Γ ε z hz p hp

end WP.V5.Local.ThinComponents
