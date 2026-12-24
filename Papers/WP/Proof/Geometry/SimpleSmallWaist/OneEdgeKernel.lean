import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.PositiveIntegral
import Papers.WP.Proof.RandomGeometry.PrimitiveSeparatingMoments
import Papers.WP.Proof.RandomGeometry.PrimitiveNonseparatingMoments

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators ENNReal
universe u v w z
namespace WP.V5.Stage1.SmallWaist
open Set MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar.Weighted

/-- The actual single-edge physical Jacobian, for an arbitrary NN Borel
weight. This identity does not replace a cut component by a supplied density. -/
lemma one_edge_scalar_integral (V : (Fin 1→ℝ)→ℝ) (L : ℝ) (f : ℝ→ℝ≥0∞) :
    (∫⁻x : Fin 1→ℝ in {x | ∀i,0≤x i},
      lengthTest L f x*ENNReal.ofReal (V x)*∏i,ENNReal.ofReal (x i))=
      ∫⁻t in Icc 0 L,f t*ENNReal.ofReal (V (fun _ => t))*ENNReal.ofReal t := by
  simp only [Fin.prod_univ_one]
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have he := (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).symm
  have ht := he.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
    (fun x : Fin 1→ℝ => lengthTest L f x*ENNReal.ofReal (V x)*ENNReal.ofReal (x 0))
    {x : Fin 1→ℝ | ∀i,0≤x i}
  have hu (t : ℝ) : (uniqueElim t : Fin 1→ℝ)=(fun _ => t) := by
    funext i
    exact uniqueElim_const t i
  have hscalar :
      (∫⁻x : Fin 1→ℝ in {x | ∀i,0≤x i},
        lengthTest L f x*ENNReal.ofReal (V x)*ENNReal.ofReal (x 0))=
      ∫⁻t in Ici 0,(Iic L).indicator f t*ENNReal.ofReal (V (fun _ => t))*ENNReal.ofReal t := by
    simpa [e,MeasurableEquiv.piUnique,Equiv.piUnique,hu,lengthTest,Set.Ici] using ht.symm
  rw [hscalar]
  have hind : (fun t => (Iic L).indicator f t*ENNReal.ofReal (V (fun _ => t))*ENNReal.ofReal t)=
      (Iic L).indicator (fun t => f t*ENNReal.ofReal (V (fun _ => t))*ENNReal.ofReal t) := by
    funext t
    by_cases h : t≤L <;> simp [Set.indicator,h]
  rw [hind,setLIntegral_indicator measurableSet_Iic]
  have hset : Iic L∩Ici (0 : ℝ)=Icc 0 L := by
    ext t
    simp only [mem_inter_iff,mem_Iic,mem_Ici,mem_Icc,and_comm]
  rw [hset]

lemma one_edge_scalar_integral_upper (V : (Fin 1→ℝ)→ℝ)
    (L B : ℝ) (f : ℝ→ℝ≥0∞)
    (hV : ∀t∈Icc (0 : ℝ) L,V (fun _ => t)≤B) :
    (∫⁻x : Fin 1→ℝ in {x | ∀i,0≤x i},
      lengthTest L f x*ENNReal.ofReal (V x)*∏i,ENNReal.ofReal (x i))≤
      ENNReal.ofReal B*(∫⁻t in Icc 0 L,f t*ENNReal.ofReal t) := by
  rw [one_edge_scalar_integral]
  calc
    _ ≤ ∫⁻t in Icc 0 L,f t*ENNReal.ofReal B*ENNReal.ofReal t := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hV t ht))) le_rfl
    _ = _ := by
      simp_rw [mul_comm (f _) (ENNReal.ofReal B),mul_assoc]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
/-- The genuine MI law for an actual orbit consumes the physical
component-volume upper bound. No curve mean or probability estimate is
inserted as an additional field. Orientation index is used exactly once. -/
lemma actual_one_edge_mean_upper {g n : ℕ} (hg : 3≤g)
    (hvol : 0<volumeModel P g n) (o : T.Orbit g n 1)
    (L B : ℝ) (f : ℝ→ℝ≥0∞) (hf : Measurable f)
    (hV : ∀t∈Icc (0 : ℝ) L,(T.cut o).volumeProduct G (fun _ => t)≤B) :
    (∫⁻X : G.Moduli g n (fun _ => 0),T.orbitSum o (lengthTest L f) X
      ∂wpProbability G g n)≤
      ENNReal.ofReal (B/volumeModel P g n)*(∫⁻t in Icc 0 L,f t*ENNReal.ofReal t) := by
  have hs : Stable g n := by unfold Stable;omega
  have hmass : G.wpMeasure g n (fun _ => 0) univ=ENNReal.ofReal (volumeModel P g n) := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hs (fun _ => le_rfl))).symm
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul,
    MI.orbit_integral o hs (by intro he;cases Prod.mk.inj he;omega)
      (by intro he;cases Prod.mk.inj he;omega) _ (lengthTest_measurable L f hf)]
  have hi := one_edge_scalar_integral_upper ((T.cut o).volumeProduct G) L B f hV
  have hc := mul_le_mul' (multicurve_coefficient_le_one T o) hi
  rw [one_mul] at hc
  apply (mul_le_mul' le_rfl hc).trans_eq
  rw [hmass,←ENNReal.ofReal_inv_of_pos hvol,←mul_assoc,
    ←ENNReal.ofReal_mul (inv_nonneg.mpr hvol.le)]
  congr 1
  congr 1
  ring

end WP.V5.Stage1.SmallWaist
