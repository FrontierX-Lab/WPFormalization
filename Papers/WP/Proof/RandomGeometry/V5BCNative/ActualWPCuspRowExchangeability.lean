import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualCuspUnitPairTransport
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPPhysicalRelabel
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledParabolicGeneration
import Papers.WP.Proof.Spectral.Funnel.ConjugateExponent.ActualConjugateExponent
import Papers.WP.Proof.Local.GenuineCutFamily.Cusp
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy

/-! A single full quotient conjugacy transporting the chosen cusp is
enough for its uniform-cusp row law. The other labels are summed over
the genuine permutation of cusp ends induced by the same conjugacy. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set MeasureTheory
open scoped MatrixGroups ENNReal BigOperators

namespace WP.V5.Brownian.BC

open WP.V5.CuspOpening WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.ReindexedCut
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.ConjugateExponentProof
open WP.Geometry.HyperbolicCusps WP.External WP.External.HyperbolicPacking

private theorem primitive_peripheral_label {Γ : SurfaceGroup} {n : ℕ}
    (P : PeripheralSystem Γ n) (g : Deck Γ) (hg : IsParabolicPSL (g : PSL2))
    (hp : IsPrimitiveDeck Γ g) : ∃ j, pslConjugateOrInverse (P.generator j) g := by
  obtain ⟨j,b,m,_,hm⟩ := (P.complete g).mp hg
  let h : Deck Γ →* Deck Γ := (MulAut.conj b).toMonoidHom
  have hM : g = h (P.generator j)^m := by
    rw [←map_zpow]
    exact hm
  rcases primitive_zpow_exponent (h (P.generator j)) g hp.1 hp.2 m hM with hm₁|hm₁
  · refine ⟨j,b,Or.inl ?_⟩
    rw [hm₁,zpow_one] at hM
    exact hM
  · refine ⟨j,b,Or.inr ?_⟩
    rw [hm₁,zpow_neg_one,←map_inv] at hM
    exact hM

/-- The same complete conjugacy bijects all primitive unoriented
peripheral classes on the two original surfaces. -/
theorem original_cusp_labels_conjugacy_perm {Γ Λ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Λ n)
    (a : PSL2) (ha : Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group) :
    ∃ p : Equiv.Perm (Fin n), ∀ i,
      pslConjugateOrInverse (D.peripheral.generator (p i))
        (conjugateDeckEquiv Γ Λ a ha (C.peripheral.generator i)) := by
  let A := conjugateDeckEquiv Γ Λ a ha
  have hMatch (i : Fin n) : ∃ j,
      pslConjugateOrInverse (D.peripheral.generator j) (A (C.peripheral.generator i)) := by
    refine primitive_peripheral_label D.peripheral _ ?_ ?_
    · rw [conjugateDeckEquiv_coe]
      exact (isParabolicPSL_conjugate_iff a _).mpr (C.peripheral.parabolic i)
    · refine ⟨fun he => (C.peripheral.primitive i).1 (A.injective (by simpa only [map_one] using he)),?_⟩
      intro b m hm he
      apply (C.peripheral.primitive i).2 (A.symm b) m hm
      apply A.injective
      rwa [map_pow,A.apply_symm_apply]
  choose p hp using hMatch
  have hInjective : Function.Injective p := by
    intro i j he
    by_contra hne
    have hr : pslConjugateOrInverse (A (C.peripheral.generator i)) (A (C.peripheral.generator j)) :=
      pslConjugate_trans (pslConjugate_symm (hp i)) (he.symm ▸ hp j)
    obtain ⟨b,hb|hb⟩ := hr
    · refine C.peripheral.distinct i j hne ⟨A.symm b,Or.inl ?_⟩
      apply A.injective
      simpa only [map_mul,map_inv,A.apply_symm_apply] using hb
    · refine C.peripheral.distinct i j hne ⟨A.symm b,Or.inr ?_⟩
      apply A.injective
      simpa only [map_mul,map_inv,A.apply_symm_apply] using hb
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hInjective),hp⟩

/-- One transported chosen cusp is enough to retain the original row
when the second mark is uniform among every actual cusp. -/
theorem original_cusp_unit_proxy_row_sum_conj {Γ Λ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Λ n)
    (a : PSL2) (ha : Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group)
    (i j : Fin n)
    (hMark : a*(C.peripheral.generator i : PSL2)*a⁻¹ = (D.peripheral.generator j : PSL2) ∨
      a*(C.peripheral.generator i : PSL2)*a⁻¹ = (D.peripheral.generator j : PSL2)⁻¹)
    (φ : ℝ → ℝ≥0∞) :
    (∑ k, φ (liftedLabelledUnitProxyDistance C i k)) =
      ∑ k, φ (liftedLabelledUnitProxyDistance D j k) := by
  classical
  obtain ⟨p,hp⟩ := original_cusp_labels_conjugacy_perm C D a ha
  have hI : a*(C.peripheral.generator i : PSL2)*a⁻¹ =
      ((1:Deck Λ):PSL2)*(D.peripheral.generator j : PSL2)*(((1:Deck Λ):PSL2)⁻¹) ∨
    a*(C.peripheral.generator i : PSL2)*a⁻¹ =
      ((1:Deck Λ):PSL2)*(D.peripheral.generator j : PSL2)⁻¹*(((1:Deck Λ):PSL2)⁻¹) := by
    simpa only [Subgroup.coe_one,one_mul,inv_one,mul_one] using hMark
  calc
    _ = ∑ k, φ (liftedLabelledUnitProxyDistance D j (p k)) := by
      apply Finset.sum_congr rfl
      intro k _
      obtain ⟨b,hb|hb⟩ := hp k
      · exact congrArg φ (liftedLabelledUnitProxyDistance_conj C D a ha i k j (p k) 1 b hI
          (Or.inl (congrArg Subtype.val hb)))
      · exact congrArg φ (liftedLabelledUnitProxyDistance_conj C D a ha i k j (p k) 1 b hI
          (Or.inr (congrArg Subtype.val hb)))
    _ = _ := Equiv.sum_comp p (fun k => φ (liftedLabelledUnitProxyDistance D j k))

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc}

/-- Relabeling on the original WP source identifies any fixed cusp row
with the distinguished row after integration. Its existing single-mark
geometry provides the full symmetry needed in Proposition 43. -/
theorem original_wp_cusp_row_sum_relabel
    (W : ClassicalWPSource SB) (hRelabel : ClassicalWPPhysicalCuspRelabeling W)
    (n : ℕ) (hs : WP.Stable 0 n) (i j : Fin n) (φ : ℝ → ℝ≥0∞) :
    ∃ e : G.Moduli 0 n (fun _ => 0) ≃ᵐ G.Moduli 0 n (fun _ => 0),
      MeasurePreserving e (wpProbability G 0 n) (wpProbability G 0 n) ∧
      ∀ X,
        (∑ k, φ (liftedLabelledUnitProxyDistance ((W.typeData 0 n hs).sourceCusps X) i k)) =
          ∑ k, φ (liftedLabelledUnitProxyDistance ((W.typeData 0 n hs).sourceCusps (e X)) j k) := by
  obtain ⟨e,hMP,hGeo⟩ := hRelabel n hs (Equiv.swap i j)
  have hProb : MeasurePreserving e (wpProbability G 0 n) (wpProbability G 0 n) := by
    refine ⟨e.measurable,?_⟩
    unfold wpProbability
    rw [Measure.map_smul _ e.measurable.aemeasurable,hMP.map_eq]
  refine ⟨e,hProb,fun X => ?_⟩
  obtain ⟨a,ha,hI⟩ := hGeo X i
  rw [Equiv.swap_apply_left] at hI
  exact original_cusp_unit_proxy_row_sum_conj _ _ a ha i j hI φ

end WP.V5.Brownian.BC
