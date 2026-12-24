import Papers.WP.Proof.Local.T0.ClassicalFuchsian
import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.NativeCover
import Mathlib.Topology.Homotopy.Lifting

/-! Connected thin components and their based monodromy on the original
effective hyperbolic quotient. The parameter is displacement, twice the
injectivity-radius threshold in Appendix W. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane Pointwise unitInterval

namespace WP.V5.Local.ThinComponents

open WP.V5.Local WP.V5.Local.Representation WP.V5.RootedHolonomy WP.V5.ClassicalFuchsian

variable (Γ : SurfaceGroup)

local instance : IsCancelSMul (Deck Γ) ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree (Deck Γ) Γ.property.2

/-- The original upstairs locus of nonidentity deck displacement below ε. -/
def upstairsThin (ε : ℝ) : Set ℍ :=
  {z | ∃ a : Deck Γ, a ≠ 1 ∧ dist z ((a : PSL2) • z) < ε}

/-- The physical thin locus in the original complete effective quotient. -/
def thinLocus (ε : ℝ) : Set (OrbitSurface Γ) :=
  projection Γ '' upstairsThin Γ ε

theorem isOpen_upstairsThin (ε : ℝ) : IsOpen (upstairsThin Γ ε) := by
  have he : upstairsThin Γ ε =
      ⋃ a : {a : Deck Γ // a ≠ 1}, {z : ℍ | dist z ((a.val : PSL2) • z) < ε} := by
    ext z
    simp only [upstairsThin, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩, fun ⟨a, h⟩ => ⟨a.val, a.property, h⟩⟩
  rw [he]
  exact isOpen_iUnion (fun a => isOpen_lt
    (continuous_id.dist (continuous_const_smul (a.val : PSL2))) continuous_const)

theorem isOpen_thinLocus (ε : ℝ) : IsOpen (thinLocus Γ ε) :=
  (isOpenQuotientMap_projection Γ).isOpenMap _ (isOpen_upstairsThin Γ ε)

private theorem translated_small_mover (ε : ℝ) (z : ℍ) (a g : Deck Γ)
    (hsmall : dist z ((a : PSL2) • z) < ε) :
    dist (g • z) (((g*a*g⁻¹ : Deck Γ) : PSL2) • (g • z)) < ε := by
  change dist ((g : PSL2) • z)
    (((g : PSL2) * (a : PSL2) * (g : PSL2)⁻¹) • ((g : PSL2) • z)) < ε
  simpa only [mul_smul, inv_smul_smul, (isometry_smul ℍ (g : PSL2)).dist_eq] using hsmall

private theorem conjugated_ne_one (a : Deck Γ) (ha : a ≠ 1) (g : Deck Γ) :
    g*a*g⁻¹ ≠ 1 :=
  fun h => ha ((MulAut.conj g).injective (h.trans (map_one (MulAut.conj g)).symm))

private theorem smul_mem_upstairsThin (ε : ℝ) (g : Deck Γ) {z : ℍ}
    (hz : z ∈ upstairsThin Γ ε) : g • z ∈ upstairsThin Γ ε := by
  obtain ⟨a, ha, hs⟩ := hz
  exact ⟨g*a*g⁻¹, conjugated_ne_one Γ a ha g, translated_small_mover Γ ε z a g hs⟩

private theorem upstairsThin_image_smul (ε : ℝ) (g : Deck Γ) :
    (Homeomorph.smul g : ℍ ≃ₜ ℍ) '' upstairsThin Γ ε = upstairsThin Γ ε := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact smul_mem_upstairsThin Γ ε g hz
  · intro z hz
    exact ⟨g⁻¹ • z, smul_mem_upstairsThin Γ ε g⁻¹ hz, smul_inv_smul g z⟩

/-- The actual thin set downstairs has exactly the original invariant
small-displacement locus as its preimage. -/
theorem preimage_thinLocus (ε : ℝ) : projection Γ ⁻¹' thinLocus Γ ε = upstairsThin Γ ε := by
  ext z
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨g, hg⟩ := (projection_eq_iff Γ w z).mp he
    exact hg ▸ smul_mem_upstairsThin Γ ε g hw
  · intro hz
    exact ⟨z, hz, rfl⟩

private theorem commute_of_common (a b c : Deck Γ) (hb : b ≠ 1)
    (hab : Commute (b : PSL2) (a : PSL2)) (hbc : Commute (b : PSL2) (c : PSL2)) :
    Commute (a : PSL2) (c : PSL2) := by
  have hb' : (b : PSL2) ≠ 1 := fun h => hb (Subtype.ext h)
  obtain ⟨d, _, _, hD⟩ := exists_cyclic_centralizer (Deck Γ) (b : PSL2) b.property hb'
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ((hD (a : PSL2) a.property).mp hab)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp ((hD (c : PSL2) c.property).mp hbc)
  rw [← hm, ← hn]
  exact (Commute.refl d).zpow_zpow m n

private theorem commute_of_shared_neighborhood (ε : ℝ) (hε : ε ≤ 1/2)
    (z : ℍ) (a b : Deck Γ)
    (ha : dist z ((a : PSL2) • z) < ε) (hb : dist z ((b : PSL2) • z) < ε) :
    Commute (a : PSL2) (b : PSL2) :=
  commute_of_small_psl_displacement (Deck Γ) (a : PSL2) (b : PSL2) a.property b.property z
    (ha.trans_le hε) (hb.trans_le hε)

/-- Nontrivial movers seen anywhere on one actual preconnected thin subset
belong to the same commuting class. The original deck group is retained. -/
theorem commute_of_preconnected_thin (ε : ℝ) (hε : ε ≤ 1/2)
    (U : Set ℍ) (hU : IsPreconnected U) (hThin : U ⊆ upstairsThin Γ ε)
    {z w : ℍ} (hz : z ∈ U) (hw : w ∈ U) (a b : Deck Γ) (ha : a ≠ 1) (hb : b ≠ 1)
    (hda : dist z ((a : PSL2) • z) < ε) (hdb : dist w ((b : PSL2) • w) < ε) :
    Commute (a : PSL2) (b : PSL2) := by
  let S : Setoid {a : Deck Γ // a ≠ 1} :=
    { r := fun a b => Commute (a.val : PSL2) (b.val : PSL2)
      iseqv := ⟨fun a => Commute.refl (a.val : PSL2), fun h => h.symm,
        fun {a b c} hab hbc => commute_of_common Γ a.val b.val c.val b.property hab.symm hbc⟩ }
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  let q (x : U) : {a : Deck Γ // a ≠ 1} := ⟨(hThin x.property).choose, (hThin x.property).choose_spec.1⟩
  have hq (x : U) : dist x.val (((q x).val : PSL2) • x.val) < ε := (hThin x.property).choose_spec.2
  let f (x : U) : Quotient S := Quotient.mk S (q x)
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_exists_open f).mpr
    intro x
    let V : Set U := {y | dist y.val (((q x).val : PSL2) • y.val) < ε}
    have hV : IsOpen V := isOpen_lt
      (continuous_subtype_val.dist ((continuous_const_smul ((q x).val : PSL2)).comp continuous_subtype_val))
      continuous_const
    refine ⟨V, hV, hq x, ?_⟩
    intro y hy
    apply Quotient.sound
    exact commute_of_shared_neighborhood Γ ε hε y.val (q y).val (q x).val (hq y) hy
  have h₁ : Quotient.mk S ⟨a, ha⟩ = f ⟨z, hz⟩ := Quotient.sound
    (commute_of_shared_neighborhood Γ ε hε z a (q ⟨z, hz⟩).val hda (hq ⟨z, hz⟩))
  have h₂ : Quotient.mk S ⟨b, hb⟩ = f ⟨w, hw⟩ := Quotient.sound
    (commute_of_shared_neighborhood Γ ε hε w b (q ⟨w, hw⟩).val hdb (hq ⟨w, hw⟩))
  exact Quotient.exact (h₁.trans ((hf.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨w, hw⟩).trans h₂.symm))

/-- The original deck stabilizer of the actual lifted thin component. -/
def thinDeckStabilizer (ε : ℝ) (z : ℍ) : Subgroup (Deck Γ) :=
  MulAction.stabilizer (Deck Γ) (connectedComponentIn (upstairsThin Γ ε) z)

theorem mem_thinDeckStabilizer_iff (ε : ℝ) (z : ℍ) (hz : z ∈ upstairsThin Γ ε) (g : Deck Γ) :
    g ∈ thinDeckStabilizer Γ ε z ↔
      g • z ∈ connectedComponentIn (upstairsThin Γ ε) z := by
  change g • connectedComponentIn (upstairsThin Γ ε) z =
      connectedComponentIn (upstairsThin Γ ε) z ↔ _
  have hImage : g • connectedComponentIn (upstairsThin Γ ε) z =
      connectedComponentIn (upstairsThin Γ ε) (g • z) := by
    change (Homeomorph.smul g : ℍ ≃ₜ ℍ) '' connectedComponentIn (upstairsThin Γ ε) z = _
    rw [(Homeomorph.smul g : ℍ ≃ₜ ℍ).image_connectedComponentIn hz, upstairsThin_image_smul Γ ε g]
    rfl
  rw [hImage]
  exact ⟨fun h => h ▸ mem_connectedComponentIn (smul_mem_upstairsThin Γ ε g hz),
    fun h => (connectedComponentIn_eq h).symm⟩

theorem commute_of_thinDeckStabilizer_mem (ε : ℝ) (hε : ε ≤ 1/2)
    (z : ℍ) (a : Deck Γ) (ha : a ≠ 1) (hda : dist z ((a : PSL2) • z) < ε)
    (g : Deck Γ) (hg : g ∈ thinDeckStabilizer Γ ε z) : Commute (a : PSL2) (g : PSL2) := by
  have hz : z ∈ upstairsThin Γ ε := ⟨a, ha, hda⟩
  have hg' := (mem_thinDeckStabilizer_iff Γ ε z hz g).mp hg
  let U := connectedComponentIn (upstairsThin Γ ε) z
  let b := g*a*g⁻¹
  have hComm := commute_of_preconnected_thin Γ ε hε U isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn hz) hg' a b ha
    (conjugated_ne_one Γ a ha g) hda (translated_small_mover Γ ε z a g hda)
  have ha' : (a : PSL2) ≠ 1 := fun h => ha (Subtype.ext h)
  exact commute_of_commute_conjugate (Deck Γ) (a : PSL2) (g : PSL2) a.property ha' g.property hComm

/-- The literal deck stabilizer is contained in the actual infinite cyclic
centralizer of any chosen nontrivial small mover at the lift. -/
theorem thinDeckStabilizer_le_cyclic (ε : ℝ) (hε : ε ≤ 1/2)
    (z : ℍ) (hz : z ∈ upstairsThin Γ ε) :
    ∃ c : Deck Γ, ¬IsOfFinOrder (c : PSL2) ∧ thinDeckStabilizer Γ ε z ≤ Subgroup.zpowers c := by
  obtain ⟨a, ha, hda⟩ := hz
  have ha' : (a : PSL2) ≠ 1 := fun h => ha (Subtype.ext h)
  obtain ⟨c, hc, hInf, hCent⟩ := exists_cyclic_centralizer (Deck Γ) (a : PSL2) a.property ha'
  refine ⟨⟨c, hc⟩, hInf, ?_⟩
  intro g hg
  have hG := commute_of_thinDeckStabilizer_mem Γ ε hε z a ha hda g hg
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp ((hCent (g : PSL2) g.property).mp hG)
  exact ⟨n, Subtype.ext (by simpa only [Subgroup.coe_zpow] using hn)⟩

/-- Every genuine lifted connected thin component has cyclic stabilizer. -/
theorem thinDeckStabilizer_isCyclic (ε : ℝ) (hε : ε ≤ 1/2)
    (z : ℍ) (hz : z ∈ upstairsThin Γ ε) : IsCyclic (thinDeckStabilizer Γ ε z) := by
  obtain ⟨c, _, hLe⟩ := thinDeckStabilizer_le_cyclic Γ ε hε z hz
  exact isCyclic_of_injective (Subgroup.inclusion hLe) (Subgroup.inclusion_injective hLe)

/-- Each lifted component projects onto the whole original connected thin
component. The reverse inclusion uses one true lifted path. -/
theorem projection_thin_component (ε : ℝ) (z : ℍ) (hz : z ∈ upstairsThin Γ ε) :
    projection Γ '' connectedComponentIn (upstairsThin Γ ε) z =
      connectedComponentIn (thinLocus Γ ε) (projection Γ z) := by
  have hp := continuous_projection Γ
  have hz' : projection Γ z ∈ thinLocus Γ ε := ⟨z, hz, rfl⟩
  apply Subset.antisymm (hp.continuousOn.image_connectedComponentIn_subset hz)
  intro x hx
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let V := connectedComponentIn (thinLocus Γ ε) (projection Γ z)
  have hV : IsPathConnected V := ((isOpen_thinLocus Γ ε).connectedComponentIn).isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hz')
  let path := (hV.joinedIn _ (mem_connectedComponentIn hz') x hx)
  let p := path.somePath
  let cover := ConformalWitness.CompactTopology.projection_isCoveringMap Γ
  let F := cover.liftPath p.toContinuousMap z p.source
  have hProj := cover.liftPath_lifts p.toContinuousMap z p.source
  have hF0 := cover.liftPath_zero p.toContinuousMap z p.source
  have hF : range F ⊆ upstairsThin Γ ε := by
    rintro _ ⟨t, rfl⟩
    rw [← preimage_thinLocus Γ ε]
    change projection Γ (F t) ∈ thinLocus Γ ε
    rw [show projection Γ (F t) = p t from congrFun hProj t]
    exact connectedComponentIn_subset _ _ (path.somePath_mem t)
  have hzF : z ∈ range F := ⟨0, hF0⟩
  have hFC := (isPreconnected_range F.continuous).subset_connectedComponentIn hzF hF
  exact ⟨F 1, hFC (mem_range_self 1), (congrFun hProj 1).trans p.target⟩

/-- The actual based-loop monodromy lies in the stabilizer of the same
lifted thin component. The loop may be any continuous based loop supported
in the original downstairs component. -/
theorem thin_loop_monodromy_mem_stabilizer (ε : ℝ) (z : ℍ) (hz : z ∈ upstairsThin Γ ε)
    (p : Path (projection Γ z) (projection Γ z))
    (hP : ∀ t, p t ∈ connectedComponentIn (thinLocus Γ ε) (projection Γ z)) :
    let cover := ConformalWitness.CompactTopology.projection_isQuotientCoveringMap Γ
    ((cover.fundamentalGroupEquiv ⟨z, rfl⟩) (FundamentalGroup.fromPath ⟦p⟧)).unop ∈
      thinDeckStabilizer Γ ε z := by
  let cover := ConformalWitness.CompactTopology.projection_isQuotientCoveringMap Γ
  let q := cover.isCoveringMap
  let F := q.liftPath p.toContinuousMap z p.source
  have hProj := q.liftPath_lifts p.toContinuousMap z p.source
  have hF0 := q.liftPath_zero p.toContinuousMap z p.source
  have hF : range F ⊆ upstairsThin Γ ε := by
    rintro _ ⟨t, rfl⟩
    rw [← preimage_thinLocus Γ ε]
    change projection Γ (F t) ∈ thinLocus Γ ε
    rw [show projection Γ (F t) = p t from congrFun hProj t]
    exact connectedComponentIn_subset _ _ (hP t)
  have hzF : z ∈ range F := ⟨0, hF0⟩
  have hFC := (isPreconnected_range F.continuous).subset_connectedComponentIn hzF hF
  let g := ((cover.fundamentalGroupEquiv ⟨z, rfl⟩) (FundamentalGroup.fromPath ⟦p⟧)).unop
  have hEnd : g • z = F 1 := by
    exact cover.unop_fundamentalGroupToMulOpposite_smul
  change g ∈ thinDeckStabilizer Γ ε z
  apply (mem_thinDeckStabilizer_iff Γ ε z hz g).mpr
  rw [hEnd]
  exact hFC (mem_range_self 1)

end WP.V5.Local.ThinComponents
