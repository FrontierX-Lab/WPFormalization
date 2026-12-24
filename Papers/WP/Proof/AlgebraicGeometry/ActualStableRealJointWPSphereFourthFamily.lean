import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFourthAtlas

/-! Analytic local lift of any varying configuration of three finite labels and infinity. -/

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

open SmoothCurves
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "C₄" => StableMarkedCurveFamily G₀ 0 4
local notation "V" => Model (WP.dimension 0 4)
variable (C : C₄) [Smooth C.prestable.projection]
    (D : C₄) [Smooth D.prestable.projection]
    (i : Index (families h₄))
local notation "Y" q:max => Pieces.curve (domains h₄) i q

variable (B : StableMarkedCurveFamily G₀ 0 3) [Smooth B.prestable.projection]
local notation "P₃" => Surface h₃ B
local notation "L₃" => loc h₃ B false
local notation "p∞" => loc h₃ B true 0
local notation "K₄" c:max => Surface h₄ c ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ P₃

theorem fourth_lift (C : C₄) [Smooth C.prestable.projection] {b : ℂ}
    (hb : marked h₄ (3 : Fin 4) = loc h₄ C false b) :
    ∃ (j : Index (families h₄)) (y : ℂ → V),
      AnalyticAt ℂ y b ∧ ∀ᶠ w in 𝓝 b,
      ∃ (_ : Smooth (Pieces.curve (domains h₄) j (y w)).prestable.projection)
        (_ : y w ∈ valid h₄ j),
        marked h₄ (3 : Fin 4) = loc h₄ (Pieces.curve (domains h₄) j (y w)) false w := by
  obtain ⟨j, x, hx, ⟨m⟩⟩ := (domains h₄).covers (atlas h₄) C
  let _ := smooth_transfer m (inferInstance : Smooth C.prestable.projection)
  have hv : x ∈ valid h₄ j := by
    unfold valid
    change complexify _ ((complexify _).symm x) ∈ _ ∧ _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hx, inferInstance⟩
  let E := analytify h₄ m
  have hi : marked h₄ (3 : Fin 4) =
      loc h₄ (Pieces.curve (domains h₄) j x) false b := by
    apply (mark_value _ _ _ _).mp
    have h' := frame_natural h₄ E (marked h₄ (3 : Fin 4))
    rw [E.property, hb, loc_apply] at h'
    exact h'.symm
  exact ⟨j, inverse_chart j x hv hi⟩

theorem analytic_four {a : ℂ} {f : ℂ → Fin 3 → ℂ}
    (hf : ∀ j, AnalyticAt ℂ (fun z => f z j) a)
    (hn : ∀ᶠ z in 𝓝 a, Function.Injective (f z)) :
    ∃ (j : Index (families h₄)) (y : ℂ → V), AnalyticAt ℂ y a ∧ ∀ᶠ z in 𝓝 a,
      ∃ (_ : Smooth (Pieces.curve (domains h₄) j (y z)).prestable.projection)
        (_ : y z ∈ valid h₄ j)
        (K : K₄ (Pieces.curve (domains h₄) j (y z))),
        (∀ j : Fin 3, K (marked h₄ j.castSucc) = L₃ (f z j)) ∧
          K (marked h₄ (Fin.last 3)) = p∞ := by
  let g := normalizedFourth ∘ f
  have hg : AnalyticAt ℂ g a :=
    ((hf 1).sub (hf 2)).div ((hf 1).sub (hf 0))
      (sub_ne_zero.mpr (hn.self_of_nhds.ne (by decide)))
  obtain ⟨F, hs, _, _, _, ht⟩ := normalized_realize B (f a) hn.self_of_nhds
  obtain ⟨j, l, hl, hu⟩ := fourth_lift F ht
  change AnalyticAt ℂ l (g a) at hl
  refine ⟨j, l ∘ g, hl.comp hg, ?_⟩
  filter_upwards [hn, hg.continuousAt.eventually hu] with z hz hz'
  obtain ⟨ht, hv, hc⟩ := hz'
  obtain ⟨D, hD, E, hE, hTop, hd⟩ := normalized_realize B (f z) hz
  obtain ⟨m⟩ := same_fourth _ _ hc hd
  let K := (analyticTransport h₄ m).trans E
  have h (k : Fin 4) : K (marked h₄ k) = E (marked h₄ k) :=
    congrArg E (transport_marked h₄ m k)
  exact ⟨ht, hv, K, fun t => (h _).trans (hE t), (h _).trans hTop⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
