import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLevelPairChart
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! Connected neighborhoods adapted to the smooth relative level charts. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology

namespace WP.Spectral.RelativeGeodesic

/-- A regular slice in a planar chart has connected neighborhoods in the
level, both for an ordinary interval and for a boundary half-interval. -/
theorem exists_connected_level_neighborhood (S : Set ℂ) (x : S) (N : Set ℂ)
    (hN : IsOpen N) (hxN : (x : ℂ) ∈ N)
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (hx : (x : ℂ) ∈ e.source)
    (r : ℝ) (J : Set ℝ) (hJ : Convex ℝ J)
    (heq : ∀ w ∈ N, w ∈ S ↔ e w ∈ ({r} : Set ℝ) ×ˢ J)
    (U : Set S) (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, IsPreconnected V ∧ V ⊆ U := by
  obtain ⟨O, hO, hOU⟩ := (mem_nhds_subtype S x U).mp hU
  obtain ⟨O', hO'O, hO', hxO⟩ := _root_.mem_nhds_iff.mp hO
  let D := e.source ∩ (N ∩ O')
  have hD : IsOpen D := e.open_source.inter (hN.inter hO')
  have hxD : (x : ℂ) ∈ D := ⟨hx, hxN, hxO⟩
  have hDsub : D ⊆ e.source := inter_subset_left
  have hE : IsOpen (e '' D) := e.isOpen_image_of_subset_source hD hDsub
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (hE.mem_nhds (mem_image_of_mem e hxD))
  let B := ball (e x) δ
  have hBT : B ⊆ e.target := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hsmall hw
    exact e.map_source hz.1
  let O₂ := e.symm '' B
  have hO₂ : IsOpen O₂ := e.isOpen_image_symm_of_subset_target isOpen_ball hBT
  have hxO₂ : (x : ℂ) ∈ O₂ := ⟨e x, mem_ball_self hδ, e.left_inv hx⟩
  have hO₂D : O₂ ⊆ D := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, he⟩ := hsmall hw
    rw [← he, e.left_inv hz.1]
    exact hz
  let V : Set S := Subtype.val ⁻¹' O₂
  refine ⟨V, (hO₂.preimage continuous_subtype_val).mem_nhds hxO₂, ?_,
    fun y hy => hOU (hO'O (hO₂D hy).2.2)⟩
  have hxE : e x ∈ ({r} : Set ℝ) ×ˢ J := (heq x hxN).mp x.property
  have hr : (e x).1 = r := hxE.1
  let I := ball (e x).2 δ ∩ J
  have hI : IsPreconnected I := ((convex_ball _ _).inter hJ).isPreconnected
  have hIB (t : ℝ) (ht : t ∈ I) : (r, t) ∈ B := by
    change (r, t) ∈ ball (e x) δ
    have he : ((e x).1, (e x).2) = e x := Prod.eta _
    rw [← he, ← ball_prod_same]
    exact ⟨by rw [hr]; exact mem_ball_self hδ, ht.1⟩
  have hin : IsPreconnected (e.source ∩ e ⁻¹' ({r} ×ˢ I)) :=
    isPreconnected_regular_level_chart_slice e r I hI (fun t ht => hBT (hIB t ht))
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  convert hin using 1
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyD : (y : ℂ) ∈ D := hO₂D hy
    obtain ⟨z, hz, hzy⟩ : ∃ z ∈ B, e.symm z = (y : ℂ) := hy
    have hey : e (y : ℂ) = z := by rw [← hzy, e.right_inv (hBT hz)]
    have hyE := (heq (y : ℂ) hyD.2.1).mp y.property
    have hball : z.2 ∈ ball (e x).2 δ := by
      change z ∈ ball (e x) δ at hz
      rw [← Prod.eta (e x), ← ball_prod_same] at hz
      exact hz.2
    exact ⟨hyD.1, hyE.1, hey.symm ▸ hball, hyE.2⟩
  · rintro ⟨hw, hwE, hwB, hwJ⟩
    have hrw : (e w).1 = r := hwE
    have hwprod : (r, (e w).2) = e w := Prod.ext hrw.symm rfl
    have hwB' : e w ∈ B := hwprod ▸ hIB _ ⟨hwB, hwJ⟩
    have hwO : w ∈ O₂ := ⟨e w, hwB', e.left_inv hw⟩
    have hwS := (heq w (hO₂D hwO).2.1).mpr ⟨hwE, hwJ⟩
    exact ⟨⟨w, hwS⟩, hwO, rfl⟩

end WP.Spectral.RelativeGeodesic
