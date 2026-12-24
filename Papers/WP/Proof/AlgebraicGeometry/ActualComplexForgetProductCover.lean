import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkedProduct

/-! Select a finite disk system on which every product has a smooth nonvanishing factor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace Orders

open SignedDegree Deligne.Adjunction

attribute [local instance] separated

local notation "X" => C.prestable.curve

variable {j : C.prestable.curve}
    (B : SignedDegree.Differential (Deligne.Adjunction.atlas C) j)



open Pieces.Moving.Radial
variable [Smooth C.prestable.projection] (D : Patch F C)

local notation "Ω" => Deligne.Adjunction.atlas C
local notation "m" => System.mass (C := C) (location B) (amount B) (D.disk.point 0)

structure Display where
  index : X
  u : ℂ → ℂ
  smooth : ContDiff ℝ ∞ u
  live : ∀ z, u z ≠ 0
  inside : ∀ z ∈ ball (0 : ℂ) D.disk.r, ⊤ ≤ D.disk.point z ⁻¹ᵁ ((Ω) index).originalOpen
  analytic : ∀ z ∈ ball (0 : ℂ) D.disk.r, AnalyticAt ℂ (D.scalar index) z
  off : ∀ z ∈ ball (0 : ℂ) D.disk.r, z ≠ 0 →
    (⊤ ≤ D.disk.point z ⁻¹ᵁ ((Ω) j).originalOpen) ∧
    D.scalar index z * D.disk.ratio Ω index j z = localSection u m z

theorem trim_display (h : hasOrder D) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ h l, Nonempty (Display B (D.trim r h l)) := by
  obtain ⟨i,u,hu,hn,hf⟩ := product_expression B D h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hf
  filter_upwards [gt_mem_nhds hr] with a ha hp hl
  have hx := ball_subset_ball (x := (0 : ℂ)) (le_of_lt (show a < r from ha))
  exact ⟨i,u,hu,hn,fun _ hz => (hb (hx hz)).1,fun _ hz => (hb (hx hz)).2.1,
    fun _ hz => (hb (hx hz)).2.2⟩

theorem covered (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (ho : ∀ D : Patch F C, hasOrder D) :
    ∃ S : System F C, (∀ i, (S.patch i).protects (location B)) ∧
      Nonempty (∀ i, Display B (S.patch i)) := by
  obtain ⟨S,h⟩ := System.choose_on (F := F) (C := C) (location B) he hY hZ
    (fun D => Nonempty (Display B D)) (fun D => trim_display B D (ho D))
  exact ⟨S,fun i => (h i).1,⟨fun i => (h i).2.some⟩⟩

end Orders

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
