import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinPSLDecoder
import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource

/-! Actual finite shape charts are injective on the original labelled WP
space as soon as they realize the two original distinguished cusps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.Brownian.BC.Geometry

open Common

universe u v w
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ppsi}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}

/-- The pointwise fixed-size finite shape chart is injective independently
of any prescribed law on the WP source or the angle cells. -/
theorem actual_finite_wp_strict_shape_chart_injective {N : ℕ} {hs : WP.Stable 0 (N + 2)}
    (W : ClassicalWPTypeSource B 0 (N + 2) hs) (F : ClassicalFiniteGeometrySource) (hN : 2 ≤ N)
    (f : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N} → G.Moduli 0 (N + 2) (fun _ => 0))
    (hOriginal : ∀ t,
      let Γ := B.group 0 (N + 2) hs (f t)
      let S := F.realize t.val
      let Λ := actualGroup S.geometry.atlas S.geometry.holonomy
      let o : Fin (N + 2) := ⟨N + 1, by omega⟩
      let i : Fin (t.val.val.1.numLeaves + 2) := ⟨t.val.val.1.numLeaves + 1, by omega⟩
      ∃ a : PSL2, Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group ∧
        (∃ d : Deck Λ, a * ((W.sourceCusps (f t)).peripheral.generator o : PSL2) * a⁻¹ =
          (d : PSL2) * (S.cusps.peripheral.generator i : PSL2) * (d : PSL2)⁻¹) ∧
        (∃ d : Deck Λ, a * ((W.sourceCusps (f t)).peripheral.generator 0 : PSL2) * a⁻¹ =
          (d : PSL2) * (S.cusps.peripheral.generator 0 : PSL2) * (d : PSL2)⁻¹)) :
    Function.Injective f := by
  intro t s he
  obtain ⟨a,hA,hAp,hAq⟩ := hOriginal t
  obtain ⟨b,hB,hBp,hBq⟩ := hOriginal s
  rw [←he] at hB hBp hBq
  let Γ := B.group 0 (N + 2) hs (f t)
  let C := W.sourceCusps (f t)
  let o : Fin (N + 2) := ⟨N + 1, by omega⟩
  apply Subtype.ext
  exact actual_finite_tree_eq_of_shared_marked_psl_surface t.val s.val (F.realize t.val)
    (F.realize s.val) (t.property.symm ▸ hN) (s.property.symm ▸ hN) Γ
    (C.peripheral.generator o) (C.peripheral.generator 0) a b hA hB hAp hBp hAq hBq

end WP.V5.Brownian.BC.Geometry
