import Papers.WP.Proof.Geometry.CuspOpeningActualCoreCutoff
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkedBadCount

/-! The rejection test for the selected physical cap uses only its actual
Nielsen core geometry. It is independent of the marked representative,
coherent lift, and finite cut relabelling. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups ENNReal
universe u v w z

namespace WP.V5.DenseCapCount
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.FN
open WP.V5.CuspOpening WP.V5.GenuineChildCut

private theorem markingOrbit_image_conjugacy {R : CofiniteSurfaceGroup} {m : ℕ}
    {P : PeripheralSystem R.val m} {L : Fin m → ℝ} {rho sigma : MarkedRepresentation P L}
    (h : MarkingOrbit rho sigma) :
    ∃ C : PSL2, (markedImage rho).val.group.map (MulAut.conj C).toMonoidHom =
      (markedImage sigma).val.group := by
  obtain ⟨f,_hf,C,hC⟩ := h
  refine ⟨C⁻¹,?_⟩
  change rho.val.hom.range.map (MulAut.conj C⁻¹).toMonoidHom = sigma.val.hom.range
  ext a
  simp only [Subgroup.mem_map,MonoidHom.mem_range,MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply,inv_inv]
  constructor
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩
    exact ⟨f.symm b,by rw [hC,f.apply_symm_apply]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨rho.val.hom (f b),⟨f b,rfl⟩,(hC b).symm⟩

/-- The intrinsic existence predicate descends to the full actual labelled
moduli quotient, before mentioning a selected cap or an observable. -/
def moduliHasOpeningCutoff {R : CofiniteSurfaceGroup} {m : ℕ}
    {P : PeripheralSystem R.val m} {L : Fin m → ℝ} (a E : ℝ≥0∞) : Moduli P L → Prop :=
  Quot.lift (fun rho : MarkedRepresentation P L => HasActualCoreOpeningCutoff (markedImage rho) a E)
    (by
      intro rho sigma h
      obtain ⟨C,hC⟩ := markingOrbit_image_conjugacy h
      exact propext (has_actual_core_opening_cutoff_conjugacy_iff _ _ C hC a E))

@[simp] theorem moduliHasOpeningCutoff_toModuli {R : CofiniteSurfaceGroup} {m : ℕ}
    {P : PeripheralSystem R.val m} {L : Fin m → ℝ} (a E : ℝ≥0∞)
    (rho : MarkedRepresentation P L) : moduliHasOpeningCutoff a E (toModuli rho) ↔
      HasActualCoreOpeningCutoff (markedImage rho) a E := Iff.rfl

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W₀ : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W₀)

/-- Rejection occurs exactly when the child's actual closed core admits
no cutoff with the given budgets. Its fibre and original-G identification
are fixed first. -/
def physicalBadOpeningFibre {n r : ℕ} (D : MulticurveCutData n r)
    (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (c : Fin D.components) (x : PositiveLengths r) (a E : ℝ≥0∞) :
    Set (G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)) :=
  {X | ¬moduliHasOpeningCutoff a E (((Slices.typeSource _ _ (st c)).toOriginal _
    (cutLengthFace D x c).nonnegative).symm X)}

theorem mem_physicalBadOpeningFibre_iff_of_representedBy {n r : ℕ}
    (D : MulticurveCutData n r) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (t : CutModuli (W0 := W₀) (D := D) Slices st) (c : Fin D.components)
    (rho : PieceRepresentation W₀ D st t.1.val c) (a E : ℝ≥0∞)
    (hρ : representedBy W₀ Slices D st t c rho) :
    t.2 c ∈ physicalBadOpeningFibre Slices D st c t.1 a E ↔
      ¬ HasActualCoreOpeningCutoff (markedImage rho) a E := by
  let e := (Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D t.1 c).nonnegative
  change e (toModuli rho) = t.2 c at hρ
  change (¬moduliHasOpeningCutoff a E (e.symm (t.2 c))) ↔ _
  rw [←hρ,e.symm_apply_apply,moduliHasOpeningCutoff_toModuli]
  rfl

variable (T : MulticurveTopology.{u,v,w,z} G H) {g n k : ℕ}

/-- The genuine cut disintegration only identifies finite cut labels.
The original selected planar child stays fixed because it is the only
genus-zero child. Both cutoff budgets are functions of the same length. -/
theorem physical_bad_opening_invariant_observable (hg : 0 < g)
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k)) (a E : (Fin 1 → ℝ) → ℝ≥0∞) :
    let D := T.cut o.val
    let c := originalCapOrbitChild T o
    let st := T.cut_stable o.val
    InvariantObservable W₀ Slices D st (badCutChildTest Slices D st c
      (fun x => physicalBadOpeningFibre Slices D st c x (a x.val) (E x.val))) := by
  dsimp only
  intro t u h
  obtain ⟨hL,e,he⟩ := h
  let c := originalCapOrbitChild T o
  have hc : e.vertexEquiv c = c := by
    apply original_cap_orbit_child_unique T hg o
    exact (e.genus_eq c).trans (original_cap_orbit_child_genus T o)
  obtain ⟨rho,sigma,C,hρ,hσ,hC,_hPeripheral⟩ := he c
  have transport (v : Fin (T.cut o.val).components) (hv : v = c)
      (sigma : PieceRepresentation W₀ (T.cut o.val) (T.cut_stable o.val) u.1.val v)
      (hσ : representedBy W₀ Slices (T.cut o.val) (T.cut_stable o.val) u v sigma)
      (hC : (markedImage rho).val.group.map (MulAut.conj C).toMonoidHom =
        (markedImage sigma).val.group) :
      t.2 c ∈ physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val) c t.1
        (a t.1.val) (E t.1.val) ↔
      u.2 c ∈ physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val) c u.1
        (a u.1.val) (E u.1.val) := by
    subst v
    have h1 := mem_physicalBadOpeningFibre_iff_of_representedBy Slices (T.cut o.val)
      (T.cut_stable o.val) t c rho (a t.1.val) (E t.1.val) hρ
    have h2 := mem_physicalBadOpeningFibre_iff_of_representedBy Slices (T.cut o.val)
      (T.cut_stable o.val) u c sigma (a u.1.val) (E u.1.val) hσ
    have hCut := has_actual_core_opening_cutoff_conjugacy_iff _ _ C hC (a t.1.val) (E t.1.val)
    rw [congrArg a hL,congrArg E hL] at hCut h1
    rw [congrArg a hL,congrArg E hL]
    exact h1.trans (hCut.not.trans h2.symm)
  have hReject := transport (e.vertexEquiv c) hc sigma hσ hC
  classical
  change indicator _ (fun _ => (1:ℝ≥0∞)) (t.2 c) = indicator _ (fun _ => (1:ℝ≥0∞)) (u.2 c)
  simp only [indicator]
  exact if_congr hReject rfl rfl

end WP.V5.DenseCapCount
