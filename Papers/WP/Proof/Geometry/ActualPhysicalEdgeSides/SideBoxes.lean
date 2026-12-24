import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
universe u
open Set Topology
namespace WP.V5.Stage1.PhysicalSides

def sideBox (t r : ℝ) (side : Bool) : Set (ℝ×ℝ):=
  Ioo (t-r) (t+r) ×ˢ (if side then Ioo 0 r else Ioo (-r) 0)

def sideProbe (t r : ℝ) (side : Bool) : ℝ×ℝ:=(t,if side then r/2 else -r/2)

theorem sideProbe_mem (t r : ℝ) (hr:0<r) (b:Bool) :sideProbe t r b∈sideBox t r b:=by
  cases b <;> dsimp [sideProbe,sideBox] <;> constructor <;> constructor <;> linarith

theorem sideBox_shift_subset (t u r R : ℝ) (b:Bool)
    (h:|u-t|+r≤R) :sideBox u r b⊆sideBox t R b:=by
  have hr:r≤R:=by linarith [abs_nonneg (u-t)]
  have hlo: -|u-t|≤u-t:=neg_abs_le (u-t)
  have hhi:u-t≤|u-t|:=le_abs_self (u-t)
  rintro p ⟨hp,hp2⟩
  refine ⟨⟨by linarith [hp.1],by linarith [hp.2]⟩,?_⟩
  cases b <;> dsimp at hp2 ⊢
  · exact ⟨by linarith [hp2.1],hp2.2⟩
  · exact ⟨hp2.1,by linarith [hp2.2]⟩

theorem sideBox_preconnected (t r : ℝ) (b:Bool) :IsPreconnected (sideBox t r b):=by
  cases b <;> exact isPreconnected_Ioo.prod isPreconnected_Ioo

/-- An actual geometric-side germ: a genuine open half-rectangle maps
into one ACTUAL component of the deleted-graph complement. No collar
parametrization, boundary budget or side assignment is a source field. -/
def SideAdjoins {X:Type u} [TopologicalSpace X] (F:ℝ×ℝ→X) (G:Set X)
    (t:ℝ) (b:Bool) (c:ConnectedComponents {x:X //x∉G}) :Prop:=
  ∃r:ℝ,0<r ∧ ∀p∈sideBox t r b,∃h:F p∉G,ConnectedComponents.mk (⟨F p,h⟩:{x:X //x∉G})=c

/-- Any actual connected open side rectangle has an actual component. -/
theorem sideAdjoins_of_box {X:Type u} [TopologicalSpace X]
    (F:ℝ×ℝ→X) (G:Set X) (t r:ℝ) (hr:0<r) (b:Bool)
    (hF:ContinuousOn F (sideBox t r b)) (hG:∀p∈sideBox t r b,F p∉G) :
    ∃c:ConnectedComponents {x:X //x∉G},SideAdjoins F G t b c:=by
  let _ :PreconnectedSpace (sideBox t r b):=
    isPreconnected_iff_preconnectedSpace.mp (sideBox_preconnected t r b)
  let f:sideBox t r b→{x:X //x∉G}:=fun p=>⟨F p.val,hG p.val p.property⟩
  have hf:Continuous f:=(continuousOn_iff_continuous_domRestrict.mp hF).subtype_mk _
  let p0:sideBox t r b:=⟨sideProbe t r b,sideProbe_mem t r hr b⟩
  refine ⟨ConnectedComponents.mk (f p0),r,hr,fun p hp=>?_⟩
  refine ⟨hG p hp,ConnectedComponents.coe_eq_coe'.mpr ?_⟩
  exact (isPreconnected_range hf).subset_connectedComponent (mem_range_self (f:=f) p0) (mem_range_self (f:=f) ⟨p,hp⟩)

/-- Two descriptions of the SAME oriented geometric side have the same
actual component, by their genuine overlapping half-rectangles. -/
theorem sideAdjoins_unique {X:Type u} [TopologicalSpace X]
    (F:ℝ×ℝ→X) (G:Set X) (t:ℝ) (b:Bool) (c d:ConnectedComponents {x:X //x∉G})
    (hc:SideAdjoins F G t b c) (hd:SideAdjoins F G t b d) :c=d:=by
  obtain ⟨r,hr,hcr⟩:=hc
  obtain ⟨s,hs,hds⟩:=hd
  let R:=min r s
  have hR:0<R:=lt_min hr hs
  have hp:=sideProbe_mem t R hR b
  have hpr:sideProbe t R b∈sideBox t r b:=sideBox_shift_subset t t R r b (by simpa only [sub_self,abs_zero,zero_add] using (show R≤r from min_le_left r s)) hp
  have hps:sideProbe t R b∈sideBox t s b:=sideBox_shift_subset t t R s b (by simpa only [sub_self,abs_zero,zero_add] using (show R≤s from min_le_right r s)) hp
  obtain ⟨_h1,h1⟩:=hcr _ hpr
  obtain ⟨_h2,h2⟩:=hds _ hps
  exact h1.symm.trans h2

/-- The same real side component persists on an OPEN parameter interval. -/
theorem sideAdjoins_eventually {X:Type u} [TopologicalSpace X]
    (F:ℝ×ℝ→X) (G:Set X) (t:ℝ) (b:Bool) (c:ConnectedComponents {x:X //x∉G})
    (hc:SideAdjoins F G t b c) :∀ᶠu in 𝓝 t,SideAdjoins F G u b c:=by
  obtain ⟨r,hr,hc⟩:=hc
  filter_upwards [Metric.ball_mem_nhds t (half_pos hr)] with u hu
  have hu':|u-t|<r/2:=by simpa only [Metric.mem_ball,Real.dist_eq] using hu
  refine ⟨r/2,half_pos hr,fun p hp=>hc p ?_⟩
  exact sideBox_shift_subset t u (r/2) r b (by linarith) hp

end WP.V5.Stage1.PhysicalSides
