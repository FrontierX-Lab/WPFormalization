import Papers.WP.Proof.Local.GenuineCutModuli.ActualComplementPhysicalCount

/-! Append a whole interior multicurve to the old physical pants tuple, with its true gluing. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ENNReal
namespace WP.V5.Stage1.LiteralCutTransplant
open WP WP.External WP.RandomGeometry WP.Critical WP.Critical.PantsCluster
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Critical.DisjointPants WP.V5.Stage1.BorderedClassics
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.MovingEdgeBoundaryCost

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H} {g n k r : ℕ}
variable (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (o : PantsStarOrbit T g n k) (hn : 2 * k ≤ n)
open WP.V5.CommonBoundary

def retainedOldSlots (k r : ℕ) : Fin k ↪ Fin (k + r) :=
  ⟨Fin.castAdd r, Fin.castAdd_injective k r⟩

set_option maxHeartbeats 4400000 in
-- Retain the actual old indices and simultaneously identify the new projected primitives.
theorem actual_complement_joint_orbit (RG : MulticurveRestrictionGeometry G H T)
    (p : FixedBorderPantsPoint o) :
    let E := Cuts.cut o.val p.1 p.2.val p.2.property
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    let Q := E.piece c
    let proj (β : Fin r → Q.model.curves.Primitive) (i : Fin r) :=
      (A.primitiveEquiv g n p.1).symm (Q.primitiveProjection (β i))
    ∀ (β : Fin r → Q.model.curves.Primitive),
      (∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model) →
      (∀ i, SimpleTrace Q.model (β i)) →
      Pairwise (fun i j => Disjoint (Q.model.curves.trace (β i)) (Q.model.curves.trace (β j))) →
      let τ := Fin.append p.2.val (proj β)
      (∀ j, τ (retainedOldSlots k r j) = p.2.val j) ∧
      (∀ i, (A.model g n p.1).curves.trace (A.primitiveEquiv g n p.1 (proj β i)) ⊆
        Q.point '' intrinsicInterior Q.model) ∧
      ∃! q : T.Orbit g n (k + r), T.orbitMem q p.1 τ ∧
        Nonempty ((T.cut q).Gluing (retainedOldSlots k r) (T.cut o.val)) := by
  intro E c Q proj β hi hs hd τ
  let B := A.model g n p.1
  let e := A.primitiveEquiv g n p.1
  let tr (γ : H.Primitive g n p.1) := B.curves.trace (e γ)
  have hproj i : e (proj β i) = Q.primitiveProjection (β i) := e.apply_symm_apply _
  have him i : tr (proj β i) ⊆ Q.point '' intrinsicInterior Q.model := by
    dsimp only [tr]
    rw [hproj, intrinsicPiece_trace_projection]
    exact image_mono (hi i)
  have hcross (i : Fin r) (j : Fin k) : Disjoint (tr (proj β i)) (tr (p.2.val j)) := by
    apply Set.disjoint_left.mpr
    intro x hx
    have h := him i hx
    dsimp only [Q] at h
    rw [E.image_eq] at h
    obtain ⟨hcut, _⟩ := h
    exact hcut j
  have hOld (j : Fin k) : τ (Fin.castAdd r j) = p.2.val j := Fin.append_left _ _ _
  have hNew (i : Fin r) : τ (Fin.natAdd k i) = proj β i := Fin.append_right _ _ _
  have hdis (i j : Fin (k + r)) (hij : i ≠ j) : Disjoint (tr (τ i)) (tr (τ j)) := by
    revert hij
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · refine Fin.addCases (fun b h => ?_) (fun b _ => ?_) j
      · rw [hOld, hOld]
        have hab : a ≠ b := fun he => h (congrArg (Fin.castAdd r) he)
        exact (AC.disjoint_iff g n p.1 _ _
          ((T.orbit_injective o.val p.1 _ p.2.property).ne hab)).mp
            (T.orbit_disjoint o.val p.1 _ p.2.property a b hab)
      · rw [hOld, hNew]
        exact (hcross b a).symm
    · refine Fin.addCases (fun b _ => ?_) (fun b h => ?_) j
      · rw [hNew, hOld]
        exact hcross a b
      · rw [hNew, hNew]
        dsimp only [tr]
        rw [hproj, hproj]
        exact interior_projected_traces_disjoint Q _ _ (hi a) (hi b)
          (hd (fun he => h (congrArg (Fin.natAdd k) he)))
  have hinj : Injective τ := by
    intro i j he
    by_contra hne
    have h := hdis i j hne
    rw [he] at h
    exact (primitive_trace_nonempty B (e (τ j))).ne_empty (disjoint_self.mp h)
  have hsim (i) : H.simple (τ i) := by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [hOld]
      exact T.orbit_simple o.val p.1 _ p.2.property a
    · rw [hNew, AC.simple_iff]
      change SimpleTrace B (e _)
      rw [hproj]
      exact interior_primitive_projection_simple Q _ (hs a) (hi a)
  obtain ⟨q, hq, huniq⟩ := T.orbit_partition p.1 τ hinj hsim
    (fun i j h => (AC.disjoint_iff g n p.1 _ _ (hinj.ne h)).mpr (hdis i j h))
  let ι := retainedOldSlots k r
  have he : (fun j => τ (ι j)) = p.2.val := funext hOld
  have hres : T.orbitMem (RG.restrictOrbit ι q) p.1 p.2.val :=
    he ▸ RG.orbitMem_restrict ι q p.1 τ hq
  have ho : RG.restrictOrbit ι q = o.val :=
    (T.orbit_partition p.1 p.2.val (T.orbit_injective o.val p.1 _ p.2.property)
      (T.orbit_simple o.val p.1 _ p.2.property) (T.orbit_disjoint o.val p.1 _ p.2.property)).unique
      hres p.2.property
  refine ⟨hOld, him, q, ⟨hq, ?_⟩, fun d h => huniq d h.1⟩
  exact ho ▸ RG.cut_restrict ι q

end WP.V5.Stage1.LiteralCutTransplant
