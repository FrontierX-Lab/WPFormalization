import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Partition
import Papers.WP.Proof.Geometry.ShortPrimitiveAxis
import Papers.WP.Proof.Coefficients.V5SimpleWaistBounds.Repetition
import Papers.WP.Proof.Critical.PrimitiveCount
import Papers.WP.Proof.Critical.ActualNonsimpleSupport.Normalization

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.NSSecond
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicThin

/-- A proved actual Margulis consequence on the original complete B;
there is no assumed systole or lower-length field. -/
theorem nonsimple_length_half_le (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)
 (l:SL2Lift (sourceDeck B.surface))(gamma:B.curves.Primitive)(hNS:¬SimpleTrace B gamma):
 (1/2:ℝ)≤B.curves.length gamma:=by
 let :=source_lift_discrete B.surface l
 let :=source_lift_free B.surface l
 apply le_of_not_gt
 intro hshort
 apply hNS
 have hi:=raw_short_axis_injOn l.group (axisToSL B.surface l (B.curves.representative gamma)) hshort
 intro s hs t ht he
 apply hi hs ht
 apply (WP.V5.Stage1.CoherentLift.sourceIsometry B.surface hc l).injective
 change B.surface.project ((B.curves.representative gamma).axis s)=
  B.surface.project ((B.curves.representative gamma).axis t) at he
 simpa only [Function.comp_apply,WP.V5.Stage1.CoherentLift.sourceIsometry_projection,axisToSL] using he

/-- True ALL-nu unbased weight bound, uniform over nonsimple classes.
The primitive period cutoff is genuinely bounded by the half-unit theorem. -/
theorem nonsimple_primitive_weight_bound (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)
 (l:SL2Lift (sourceDeck B.surface))(gamma:B.curves.Primitive)(hNS:¬SimpleTrace B gamma)
 (f:ℝ→ℝ)(T b:ℝ)(hT:0≤T)(hb:0≤b)(hf:∀x,|f x|≤b):
 |primitiveWeight B f T gamma|≤(2*(⌊2*T⌋₊:ℝ))*b:=by
 have hl:0<B.curves.length gamma:=(B.curves.representative gamma).period_pos
 have hhalf:=nonsimple_length_half_le B hc l gamma hNS
 have hfloor:⌊T/B.curves.length gamma⌋₊≤⌊2*T⌋₊:=by
  apply Nat.floor_mono
  apply (div_le_iff₀ hl).mpr
  nlinarith
 calc
  _≤∑nu∈Finset.Icc 1 ⌊T/B.curves.length gamma⌋₊,
    |B.curves.length gamma*f ((nu:ℝ)*B.curves.length gamma)/
      Real.sinh ((nu:ℝ)*B.curves.length gamma/2)|:=Finset.abs_sum_le_sum_abs _ _
  _≤∑_nu∈Finset.Icc 1 ⌊T/B.curves.length gamma⌋₊,2*b:=by
   apply Finset.sum_le_sum
   intro nu hnu
   have hn:1≤nu:=(Finset.mem_Icc.mp hnu).1
   have hnR:(1:ℝ)≤nu:=by exact_mod_cast hn
   have hcast:((nu-1:ℕ):ℝ)+1=(nu:ℝ):=by exact_mod_cast (Nat.sub_add_cancel hn)
   have hbd:=WP.V5.CoefficientsVolume.SimpleWaist.waist_summand_bound f b
    (B.curves.length gamma) hb hf hl (nu-1)
   rw [hcast] at hbd
   apply hbd.trans
   apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hnR)).mpr
   nlinarith
  _=(⌊T/B.curves.length gamma⌋₊:ℝ)*(2*b):=by simp
  _≤(⌊2*T⌋₊:ℝ)*(2*b):=mul_le_mul_of_nonneg_right (by exact_mod_cast hfloor) (by positivity)
  _=_:=by ring

/-- Every finite ambient catalogue contained in one actual intrinsic
interior embeds into its TRUE short primitive spectrum. No global
injectivity of primitiveProjection or finite-coarea cover is assumed. -/
theorem contained_catalogue_embedding (B:BorderedGeometry.{u,v})(P:IntrinsicPiece B)
 (F:Finset B.curves.Primitive)(T:ℝ)(hlen:∀gamma∈F,B.curves.length gamma≤T)
 (hcontain:∀gamma∈F,B.curves.trace gamma⊆P.point '' intrinsicInterior P.model):
 Nonempty ({gamma:B.curves.Primitive//gamma∈F} ↪
  {alpha:P.model.curves.Primitive//alpha∈P.model.curves.short T}):=by
 let pick (gamma:{gamma:B.curves.Primitive//gamma∈F}):P.model.curves.Primitive:=
  (P.lift_interior gamma.val (hcontain gamma.val gamma.property)).choose
 have hproj(gamma:{gamma:B.curves.Primitive//gamma∈F}):P.primitiveProjection (pick gamma)=gamma.val:=
  (P.lift_interior gamma.val (hcontain gamma.val gamma.property)).choose_spec
 let lift (gamma:{gamma:B.curves.Primitive//gamma∈F}):
  {alpha:P.model.curves.Primitive//alpha∈P.model.curves.short T}:=⟨pick gamma,by
   apply (P.model.curves.mem_short T _).mpr
   change P.model.curves.length (pick gamma)≤T
   rw [←P.length_preserved,hproj]
   exact hlen gamma.val gamma.property⟩
 refine ⟨⟨lift,?_⟩⟩
 intro gamma delta he
 apply Subtype.ext
 calc
  gamma.val=P.primitiveProjection (pick gamma):=(hproj gamma).symm
  _=P.primitiveProjection (pick delta):=congrArg P.primitiveProjection (congrArg Subtype.val he)
  _=delta.val:=hproj delta

theorem contained_catalogue_card_le (B:BorderedGeometry.{u,v})(P:IntrinsicPiece B)
 (F:Finset B.curves.Primitive)(T:ℝ)(hlen:∀gamma∈F,B.curves.length gamma≤T)
 (hcontain:∀gamma∈F,B.curves.trace gamma⊆P.point '' intrinsicInterior P.model):
 F.card≤(P.model.curves.short T).card:=by
 obtain ⟨e⟩:=contained_catalogue_embedding B P F T hlen hcontain
 simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e e.injective

/-- Uniform actual catalogue cardinality from the physical area budget.
The TRUE intrinsic double is used; an infinite-coarea core cover is never
asserted to be finite area. The constant precedes every ambient P/F. -/
theorem uniform_contained_catalogue_count (A T:ℝ)(hA0:0≤A):
 ∃C:ℝ,0<C ∧∀(B:BorderedGeometry.{u,v})(P:IntrinsicPiece B),
  P.model.surface.area univ≤ENNReal.ofReal A →
  ∀F:Finset B.curves.Primitive,(∀gamma∈F,B.curves.length gamma≤T)→
   (∀gamma∈F,B.curves.trace gamma⊆P.point '' intrinsicInterior P.model)→(F.card:ℝ)≤C:=by
 obtain ⟨C,hC,hbound⟩:=WP.Critical.PrimitivePacking.bounded_primitive_count (A/(2*Real.pi)) T
 refine ⟨C,hC,?_⟩
 intro B P hArea F hlen hcontain
 have ha:(P.model.surface.area univ).toReal≤A:=by
  exact (ENNReal.toReal_mono (by simp) hArea).trans_eq (ENNReal.toReal_ofReal hA0)
 rw [P.model.gauss_bonnet,ENNReal.toReal_ofReal (by positivity)] at ha
 have hm:(P.model.negativeEuler:ℝ)≤A/(2*Real.pi):=by
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).mpr
  nlinarith
 by_cases hF:F.Nonempty
 · obtain ⟨gamma,hg⟩:=hF
   have hne:(P.point '' intrinsicInterior P.model).Nonempty:=
    (WP.Critical.ShortConfiguration.primitive_trace_nonempty B gamma).mono (hcontain gamma hg)
   obtain ⟨x,⟨q,hq,_⟩⟩:=hne
   have hpos:=WP.V5.Stage1.NonsimpleArea.negativeEuler_pos_of_intrinsicInterior_nonempty P.model ⟨q,hq⟩
   have hc:=hbound P.model P.double (by exact_mod_cast hpos) hm
   exact (show (F.card:ℝ)≤((P.model.curves.short T).card:ℝ) by
     exact_mod_cast contained_catalogue_card_le B P F T hlen hcontain).trans hc
 · have he:F=∅:=Finset.not_nonempty_iff_eq_empty.mp hF
   simpa only [he,Finset.card_empty,Nat.cast_zero] using hC.le

end WP.V5.NSSecond
