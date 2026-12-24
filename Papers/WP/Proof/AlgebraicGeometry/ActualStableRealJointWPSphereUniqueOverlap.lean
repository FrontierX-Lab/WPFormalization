import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereAnalyticArea

/-! In a chart with trivial stabilizer nearby isomorphic points coincide. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.Cohomology Physical Pieces
namespace Sphere

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} (R : P.Pairs) {i : Index Y} {x : Model d}

include R in
theorem diagonal_near (hx : x ∈ (P i).coordinates.domain)
    (hu : Subsingleton (P.curve i x ⟶ P.curve i x)) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, Nonempty (P.curve i y ⟶ P.curve i z) → y = z := by
  obtain ⟨K, hc, h₀, hK⟩ := exists_compact_subset (P i).coordinates.isOpen hx
  have hm : ∀ᶠ z in 𝓝 x, z ∈ K := mem_interior_iff_mem_nhds.mp h₀
  let _ := fibre_finite R hx hc hK
  let A := Pieces.Fibre R i i x K
  let B := toFibre R hx hK ⟨⟨x, hm.self_of_nhds⟩, 𝟙 _⟩
  have hn (b : A) (hb : b.val.1 = x) : b = B := by
    obtain ⟨⟨⟨z, hz⟩, e⟩, rfl⟩ := (toFibre_bijective R hx hK).2 b
    change z = x at hb
    subst z
    rw [Subsingleton.elim e (𝟙 _)]
  have ht : ∀ᶠ p in 𝓝 (x, x), ∀ b : A,
      (branch hx hK b p.1).1 = p.2 → b = B := by
    apply eventually_all.mpr
    intro b
    by_cases h : b.val.1 = x
    · exact Eventually.of_forall fun _ _ => hn b h
    have hq : Tendsto (fun p : Model d × Model d => (branch hx hK b p.1).1)
        (𝓝 (x, x)) (𝓝 b.val.1) := by
      have ht := (Pieces.germ hx hK b).analytic.continuousAt.tendsto
      rw [(Pieces.germ hx hK b).center] at ht
      exact ht.comp (continuous_fst.tendsto _)
    have hv : Tendsto Prod.snd (𝓝 (x, x)) (𝓝 x) := continuous_snd.tendsto _
    filter_upwards [(hq.sub hv).eventually (eventually_ne_nhds (sub_ne_zero.mpr h))] with p hp
    exact fun he => (hp (sub_eq_zero.mpr he)).elim
  rw [nhds_prod_eq] at ht
  obtain ⟨U, hU, V, hV, h⟩ := mem_prod_iff.mp ht
  let W := U ∩ V ∩ K ∩ {y | ∀ b ∈ Pieces.Fibre R i i y K,
    ∃ c : A, b = branch hx hK c y}
  refine ⟨W, inter_mem (inter_mem (inter_mem hU hV) hm) (branches_cover R hx hc hK), ?_⟩
  rintro y hy z hz ⟨e⟩
  let l := toFibre R (hK hy.1.2) hK ⟨⟨y, hy.1.2⟩, 𝟙 _⟩
  let r := toFibre R (hK hy.1.2) hK ⟨⟨z, hz.1.2⟩, e⟩
  obtain ⟨b, hb⟩ := hy.2 l.val l.property
  obtain ⟨c, hc⟩ := hy.2 r.val r.property
  have he : (branch hx hK b y).1 = y := (congrArg Prod.fst hb).symm
  have hf : (branch hx hK c y).1 = z := (congrArg Prod.fst hc).symm
  have hb' := h (a := (y, y)) ⟨hy.1.1.1, hy.1.1.2⟩ b he
  have hc' := h (a := (y, z)) ⟨hy.1.1.1, hz.1.1.2⟩ c hf
  rw [hb'] at he
  rw [hc'] at hf
  exact he.symm.trans hf

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
