import Papers.WP.Proof.Local.OriginalExteriorCoefficientReindex.Bound
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Window

/-! Actual joint physical-length integrability, derived from the genuine
uniform root bound and joint Borel source. Fixed-L WP integrability alone
is not used as a substitute for this length-space statement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical BigOperators ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.RootLengthBox
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.RootFunctional WP.V5.Spectral
open WP.V5.SourceSlotRealization WP.V5.RootRegularity WP.V5.ExteriorSeries
open WP.V5.OuterAssembly WP.V5.NativeRootBudget WP.V5.CutEdgeReindex
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0) (F : FibreFamily G)
  (hF : ∀(a b : ℕ)(st : WP.Stable a b)(L : Fin b→ℝ)(hL : ∀i,0≤L i)
    (R0 : ℝ)(hR0 : 0≤R0)(j0 : ℕ)(hj0 : 0<j0)(f : BorelWindowTest R0 j0)
    (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
    F a b st L hL R0 hR0 j0 hj0 f
      ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
      WP.V5.ActualSignedFibre.signedFibre
        (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
        R0 j0 (extendWindowTest f.val))

include hF in
theorem measurable_normalized_root_integral {k : ℕ} (p : SlotPattern k)
    (h a : ℕ) (st : WP.Stable h (a+k))
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j) :
    Measurable (fun y : PositiveLengths (Fintype.card p.Edge) =>
      normalizedFunctional h a k (rootIntegralAt p F h a st y R hR j hj f)) := by
  have hI := (measurable_sourceWPIntegral W0 S F hF h a k st R hR j hj f).comp
    (measurable_sourceRootLengths p)
  change Measurable (fun y : PositiveLengths (Fintype.card p.Edge) =>
    sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property
      R hR j hj f/(2*Real.pi^2)^(WP.dimension h (a+k)))
  exact hI.div_const _

include hF in
/-- One genuine physical-box envelope before ALL bounded root profiles,
slot patterns and Borel tests. Its test dependence is exactly linear in
the original uniform bound C. -/
theorem actual_root_jacobian_uniform_box_bound
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) :
    ∃B : ℝ,0≤B ∧ ∀(h a k : ℕ)(st : WP.Stable h (a+k))(p : SlotPattern k),
      2*h+a+k≤rootCap R j+2→∀(f : BorelWindowTest R j)(C : ℝ),
      0≤C→(∀t,|f.val t|≤C)→∀y : PositiveLengths (Fintype.card p.Edge),
      y∈physicalBox (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))→
      |normalizedFunctional h a k (rootIntegralAt p F h a st y R hR j hj f)*(∏e,y.val e)|≤B*C := by
  obtain ⟨C0,hC0,hBound⟩ := bounded_root_integral_uniform_norm W0 S F hF R hR j hj
  let W := 4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  let D := max 1 W
  have hD : 1≤D := le_max_left _ _
  refine ⟨C0*D^(rootCap R j+2),mul_nonneg hC0 (pow_nonneg (le_trans zero_le_one hD) _),?_⟩
  intro h a k st p hBudget f C hC hfC y hy
  have hk : 0<k := by
    obtain ⟨b,hb⟩ := p.hasExterior
    obtain ⟨i,_hi⟩ := p.block_nonempty b hb
    exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hslot : ∀i,(sourceRootLengths p y).val i≤W := by
    intro i
    change p.slotLengths (fun e => y.val (edgeLab p e)) i≤W
    rw [source_slot_length p (fun _ => 0) (fun t : Fin 0 => Fin.elim0 t)]
    exact hy _
  have hI := hBound h a k st hk hBudget (sourceRootLengths p y).val
    (sourceRootLengths p y).property hslot f C hC hfC
  change |normalizedFunctional h a k (rootIntegralAt p F h a st y R hR j hj f)|≤C0*C at hI
  have hr : Fintype.card p.Edge≤rootCap R j+2 := by rw [p.edge_count];omega
  have hJ0 : 0≤∏e,y.val e := Finset.prod_nonneg fun e _ => (y.property e).le
  have hJD : (∏e,y.val e)≤D^(Fintype.card p.Edge) := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s:=Finset.univ) (fun e _ => (y.property e).le)
        (fun e _ => (hy e).trans (le_max_right 1 W))
  have hJ := hJD.trans (pow_le_pow_right₀ hD hr)
  rw [abs_mul,abs_of_nonneg hJ0]
  exact (mul_le_mul hI hJ hJ0 (mul_nonneg hC0 hC)).trans_eq (by ring)

include hF in
/-- Joint length L1 on the ORIGINAL finite physical box, including its
one independent-edge Jacobian and repeated root slots. No length-space
integrability or desired bound is an input field. -/
theorem actual_normalized_root_jacobian_integrable {k : ℕ} (p : SlotPattern k)
    (h a : ℕ) (st : WP.Stable h (a+k))
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (hBudget : 2*h+a+k≤rootCap R j+2) (f : BorelWindowTest R j) :
    Integrable (fun y : PositiveLengths (Fintype.card p.Edge) =>
      normalizedFunctional h a k (rootIntegralAt p F h a st y R hR j hj f)*(∏e,y.val e))
      (orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))) := by
  let W := 4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  let mu := orderedLengthMeasure (Fintype.card p.Edge) W
  let _ : IsFiniteMeasure mu := finite_orderedLengthMeasure _ W
  obtain ⟨C0,hC0,hBound⟩ := bounded_root_integral_uniform_norm W0 S F hF R hR j hj
  obtain ⟨C,hC,hfC⟩ := f.property.2
  have hW : 0≤W := by dsimp [W];positivity
  have hk : 0<k := by
    obtain ⟨b,hb⟩ := p.hasExterior
    obtain ⟨i,_hi⟩ := p.block_nonempty b hb
    exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hm := measurable_normalized_root_integral W0 S F hF p h a st R hR j hj f
  have hJac : Measurable (fun y : PositiveLengths (Fintype.card p.Edge) => ∏e,y.val e) := by
    apply Finset.measurable_prod
    intro e _he
    exact (measurable_pi_apply e).comp measurable_subtype_coe
  have hBox : MeasurableSet (physicalBox (Fintype.card p.Edge) W) := by
    change MeasurableSet {y : PositiveLengths (Fintype.card p.Edge) | ∀e,y.val e≤W}
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro e
    exact measurableSet_le ((measurable_pi_apply e).comp measurable_subtype_coe) measurable_const
  have hAE : ∀ᵐy ∂mu,y∈physicalBox (Fintype.card p.Edge) W := ae_restrict_mem hBox
  apply (integrable_const (C0*C*W^(Fintype.card p.Edge))).mono'
    (hm.mul hJac).aestronglyMeasurable
  filter_upwards [hAE] with y hy
  have hslot : ∀i,(sourceRootLengths p y).val i≤W := by
    intro i
    change p.slotLengths (fun e => y.val (edgeLab p e)) i≤W
    rw [source_slot_length p (fun _ => 0) (fun t : Fin 0 => Fin.elim0 t)]
    exact hy _
  have hI := hBound h a k st hk hBudget (sourceRootLengths p y).val
    (sourceRootLengths p y).property hslot f C hC hfC
  change |normalizedFunctional h a k (rootIntegralAt p F h a st y R hR j hj f)|≤C0*C at hI
  have hJ0 : 0≤∏e,y.val e := Finset.prod_nonneg fun e _ => (y.property e).le
  have hJ : (∏e,y.val e)≤W^(Fintype.card p.Edge) := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s:=Finset.univ) (fun e _ => (y.property e).le) (fun e _ => hy e)
  change ‖normalizedFunctional h a k (rootIntegralAt p F h a st y R hR j hj f)*(∏e,y.val e)‖≤_
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hJ0]
  exact mul_le_mul hI hJ hJ0 (mul_nonneg hC0 hC)

end WP.V5.Stage1.RootLengthBox
