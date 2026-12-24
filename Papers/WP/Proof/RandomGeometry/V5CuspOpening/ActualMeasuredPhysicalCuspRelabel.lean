import Papers.WP.Proof.RandomGeometry.V5CuspOpening.ActualPhysicalRelabelZeroMeasure
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPPhysicalRelabel
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeStableBoundaryRelabel

/-! The actual WP relabeling transports individual physical cusp generators,
by keeping the marked conjugacies through the native pants moves. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped MatrixGroups UpperHalfPlane

universe u v w

namespace WP.V5.CuspOpening

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

private theorem conj_composes (a b : PSL2) : (MulAut.conj (b * a)).toMonoidHom =
    (MulAut.conj b).toMonoidHom.comp (MulAut.conj a).toMonoidHom := by
  ext y
  change b * a * y * (b * a)⁻¹ = b * (a * y * a⁻¹) * b⁻¹
  group

private theorem conj_cusp_composes (a b p q r : PSL2)
    (h : a * p * a⁻¹ = q ∨ a * p * a⁻¹ = q⁻¹)
    (k : b * q * b⁻¹ = r ∨ b * q * b⁻¹ = r⁻¹) :
    b * a * p * (b * a)⁻¹ = r ∨ b * a * p * (b * a)⁻¹ = r⁻¹ := by
  have hStep : b * a * p * (b * a)⁻¹ = b * (a * p * a⁻¹) * b⁻¹ := by group
  rw [hStep]
  rcases h with h | h
  · rwa [h]
  · rw [h]
    have hInv : b * q⁻¹ * b⁻¹ = (b * q * b⁻¹)⁻¹ := by group
    rw [hInv]
    rcases k with k | k
    · exact Or.inr (congrArg Inv.inv k)
    · exact Or.inl (by rw [k, inv_inv])

/-- Original WP probability symmetries preserve the given physical cusp
of every original source point, including the generator up to reversal. -/
theorem classicalWPPhysicalCuspRelabeling_of_native_pants (W : ClassicalWPSource SB)
    (S : ClassicalBorderedSlices W) : ClassicalWPPhysicalCuspRelabeling W := by
  classical
  intro n hs σ
  let T := W.typeData 0 n hs
  obtain ⟨m, hm⟩ := WP.V5.Stage1.CoherentLift.Classical.exists_real_lifting_hom
    (Deck T.reference.val) T.reference.val.property.2
  let l := liftFromHom (Deck T.reference.val) m hm
  let : IsCancelSMul (Deck T.reference.val) ℍ :=
    native_free_of_torsionFree (Deck T.reference.val) T.reference.val.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck T.reference.val) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck T.reference.val) l
  let M := G.Moduli 0 n (fun _ => 0)
  let μ := G.wpMeasure 0 n (fun _ => 0)
  let cusp (X : M) (j : Fin n) : PSL2 := (T.sourceCusps X).peripheral.generator j
  let D (X : M) := Deck (SB.group 0 n hs X)
  have hMove (f : Equiv.Perm (Fin n)) :
      ∃ e : M ≃ᵐ M, MeasurePreserving e μ μ ∧
        ∀ (X : M) (i : Fin n), ∃ a : PSL2,
          (D X).map (MulAut.conj a).toMonoidHom = D (e X) ∧
          (a * cusp X (f i) * a⁻¹ = cusp (e X) i ∨
           a * cusp X (f i) * a⁻¹ = (cusp (e X) i)⁻¹) := by
    induction f using Equiv.Perm.swap_induction_on' with
    | one =>
      refine ⟨MeasurableEquiv.refl _, MeasurePreserving.id _, fun X i => ⟨1, ?_, Or.inl ?_⟩⟩
      · change (D X).map (MulAut.conj (1 : PSL2)).toMonoidHom = D X
        have hId : (MulAut.conj (1 : PSL2)).toMonoidHom = MonoidHom.id PSL2 := by
          apply MonoidHom.ext
          intro z
          change 1 * z * (1 : PSL2)⁻¹ = z
          simp
        rw [hId, Subgroup.map_id]
      · change (1 : PSL2) * cusp X i * (1 : PSL2)⁻¹ = cusp X i
        simp
    | mul_swap f i j hij ih =>
      obtain ⟨r, hMarked⟩ := original_marked_boundary_swap_of_measured_cusp_slides_with_frames
        W S hs l (original_native_measured_cusp_slide_with_frames W S hs l)
          (fun _ => 0) (fun _ => le_rfl) i j hij
      obtain ⟨b, hb, hB⟩ := actual_source_cusp_relabel_of_marked_zero_transport W S 0 n hs
        (Equiv.swap i j) r hMarked
      obtain ⟨a, ha, hA⟩ := ih
      refine ⟨a.trans b, hb.comp ha, ?_⟩
      intro X k
      obtain ⟨c, hc, hC⟩ := hA X (Equiv.swap i j k)
      obtain ⟨d, hd, hD⟩ := hB (a X) k
      use d * c
      constructor
      · change (D X).map (MulAut.conj (d * c)).toMonoidHom = D (b (a X))
        rw [conj_composes, ← Subgroup.map_map, hc]
        exact hd
      · exact conj_cusp_composes c d (cusp X (f (Equiv.swap i j k)))
          (cusp (a X) (Equiv.swap i j k)) (cusp (b (a X)) k) hC hD
  obtain ⟨e, he, hGeo⟩ := hMove σ.symm
  refine ⟨e, he, fun X j => ?_⟩
  simpa only [σ.symm_apply_apply] using hGeo X (σ j)

end WP.V5.CuspOpening
