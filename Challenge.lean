module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Challenge Declarations for MathOverflow 279708

Public definitions and theorem statements corresponding to `Mathoverflow279708.lean`,
resolving MathOverflow Question 279708 and Questions 7(A) and 7(C) of W. Timothy Gowers (1999).
-/

@[expose] public section

namespace Mathoverflow279708

def IsOneSymmetricNorm (n : ℕ) (ν : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ x : Fin n → ℝ, 0 ≤ ν x) ∧
  (∀ x : Fin n → ℝ, ν x = 0 ↔ x = 0) ∧
  (∀ (c : ℝ) (x : Fin n → ℝ), ν (c • x) = |c| * ν x) ∧
  (∀ x y : Fin n → ℝ, ν (x + y) ≤ ν x + ν y) ∧
  (∀ i : Fin n, ν (Pi.single i 1) = 1) ∧
  (∀ (x ε : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
    (∀ i : Fin n, |ε i| = 1) → ν (fun i => ε i * x (σ i)) = ν x)

noncomputable def dualNorm {n : ℕ} (ν : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin n → ℝ, ν x ≤ 1 ∧ r = ∑ i : Fin n, x i * y i}

noncomputable def opT {n : ℕ} (ν : (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ j : Fin (n + 1), r = ν (fun i : Fin n => x (j.succAbove i))}

noncomputable def opS {n : ℕ} (ν : (Fin n → ℝ) → ℝ) : (Fin (n + 1) → ℝ) → ℝ :=
  dualNorm (opT (dualNorm ν))

inductive IsSTSpace : (n : ℕ) → ((Fin n → ℝ) → ℝ) → Prop
  | base : IsSTSpace 1 (fun x => |x 0|)
  | stepT {n : ℕ} {ν : (Fin n → ℝ) → ℝ} : IsSTSpace n ν → IsSTSpace (n + 1) (opT ν)
  | stepS {n : ℕ} {ν : (Fin n → ℝ) → ℝ} : IsSTSpace n ν → IsSTSpace (n + 1) (opS ν)

inductive STWord : ℕ → Type
  | base : STWord 1
  | stepT {n : ℕ} : STWord n → STWord (n + 1)
  | stepS {n : ℕ} : STWord n → STWord (n + 1)

def STWord.dual : {n : ℕ} → STWord n → STWord n
  | _, .base => .base
  | _, .stepT w => .stepS w.dual
  | _, .stepS w => .stepT w.dual

noncomputable def stNorm : {n : ℕ} → STWord n → (Fin n → ℝ) → ℝ
  | _, .base => fun x => |x 0|
  | _, .stepT w => opT (stNorm w)
  | _, .stepS w => opS (stNorm w)

noncomputable def stFund : {n : ℕ} → STWord n → ℕ → ℝ
  | _, .base, _ => 1
  | n + 1, .stepT w, m => stFund w (min m n)
  | n + 1, .stepS w, m =>
      if m ≤ n then stFund w m else (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * stFund w n

noncomputable def descRearr {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((List.ofFn (fun j : Fin n => |x j|)).mergeSort (· ≥ ·)).getD i.1 0

noncomputable def waterFillLevel {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  sInf {γ : ℝ | 0 ≤ γ ∧
    ∑ j : Fin (n + 1), |x j| ≤ ∑ i : Fin n, max (descRearr x i.castSucc) γ}

noncomputable def waterFill {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  max (descRearr x i.castSucc) (waterFillLevel x)

def iterT : (b : ℕ) → {n : ℕ} → STWord n → STWord (n + b)
  | 0, _, w => w
  | b + 1, _, w => .stepT (iterT b w)

def iterS : (a : ℕ) → {n : ℕ} → STWord n → STWord (n + a)
  | 0, _, w => w
  | a + 1, _, w => .stepS (iterS a w)

def interleavedWord (m : ℕ) :
    STWord (1 + (m - 1) + (m ^ 2 - m) + (m ^ 3 - m ^ 2)) :=
  iterS (m ^ 3 - m ^ 2) (iterT (m ^ 2 - m) (iterS (m - 1) .base))

def IsOrliczFunction (Φ : ℝ → ℝ) : Prop :=
  Φ 0 = 0 ∧ ContinuousOn Φ (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) Φ ∧
    ∀ u : ℝ, 0 < u → 0 < Φ u

def IsGenOrliczFunction (Φ : ℝ → ℝ) : Prop :=
  Φ 0 = 0 ∧ ContinuousOn Φ (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) Φ ∧
    (∀ u : ℝ, 0 ≤ u → 0 ≤ Φ u) ∧ ∃ u : ℝ, 0 < u ∧ 0 < Φ u

noncomputable def orliczNorm {n : ℕ} (Φ : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∑ i : Fin n, Φ (|x i| / r) ≤ 1}

noncomputable def amemiyaNorm {n : ℕ} (Φ : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ k : ℝ, 0 < k ∧ r = (1 + ∑ i : Fin n, Φ (k * |x i|)) / k}

noncomputable def gowersStep (k : ℕ) (s : ℝ) : ℝ :=
  max (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * s) (s - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)))

noncomputable def gowersOrlicz : {n : ℕ} → STWord n → ℝ → ℝ
  | _, .base, u => |u|
  | _, .stepS w, u => gowersOrlicz w u
  | n + 1, .stepT w, u => gowersStep n (gowersOrlicz w u)

noncomputable def gowersOrliczDeriv {n : ℕ} (w : STWord n) (ξ : ℝ) : ℝ :=
  if ξ < 1 / stFund w n then stFund w n / (n : ℝ)
  else if 1 ≤ ξ then 1
  else sSup {r : ℝ | ∃ m ∈ Finset.Icc 1 (n - 1),
    1 / stFund w (m + 1) ≤ ξ ∧ r = stFund w m / (m : ℝ)}

noncomputable def fenchelMinorant {n : ℕ} (w : STWord n) (u : ℝ) : ℝ :=
  sSup (insert ((stFund w n / (n : ℝ)) * |u|)
    {r : ℝ | ∃ m ∈ Finset.Icc 1 n, r = (stFund w m * |u| - 1) / (m : ℝ)})

inductive STOp : Type
  | S : STOp
  | T : STOp

def prefixSTWord (U : ℕ → STOp) : (k : ℕ) → STWord (k + 1)
  | 0 => .base
  | k + 1 =>
      match U k with
      | .S => .stepS (prefixSTWord U k)
      | .T => .stepT (prefixSTWord U k)

noncomputable def seqGowersOrlicz (U : ℕ → STOp) (u : ℝ) : ℝ :=
  sInf (Set.range fun k : ℕ => gowersOrlicz (prefixSTWord U k) u)

def MemSTSeqSpace (U : ℕ → STOp) (x : ℕ → ℝ) : Prop :=
  BddAbove (Set.range fun k : ℕ => stNorm (prefixSTWord U k) (fun i : Fin (k + 1) => x i.1))

noncomputable def stSeqNorm (U : ℕ → STOp) (x : ℕ → ℝ) : ℝ :=
  sSup (Set.range fun k : ℕ => stNorm (prefixSTWord U k) (fun i : Fin (k + 1) => x i.1))

def MemOrliczSeqSpace (Φ : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ N : ℕ, ∑ i ∈ Finset.range N, Φ (|x i| / r) ≤ 1

noncomputable def seqOrliczNorm (Φ : ℝ → ℝ) (x : ℕ → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∀ N : ℕ, ∑ i ∈ Finset.range N, Φ (|x i| / r) ≤ 1}

noncomputable def seqAmemiyaNorm (Φ : ℝ → ℝ) (x : ℕ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ k : ℝ, 0 < k ∧
    0 ≤ k * r - 1 ∧ ∀ N : ℕ, ∑ i ∈ Finset.range N, Φ (k * |x i|) ≤ k * r - 1}

def IsStepFuncOn (t : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < t ∧ (∀ s : ℝ, s < 0 ∨ t ≤ s → f s = 0) ∧
  ∃ (m : ℕ) (pts : Fin (m + 1) → ℝ) (vals : Fin m → ℝ),
    pts 0 = 0 ∧ pts (Fin.last m) = t ∧ StrictMono pts ∧
    ∀ (j : Fin m) (s : ℝ), pts j.castSucc ≤ s → s < pts j.succ → f s = vals j

def IsCompactStepFunc (f : ℝ → ℝ) : Prop :=
  ∃ t : ℝ, IsStepFuncOn t f

noncomputable def funcRearr (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s < 0 then 0
  else sInf {y : ℝ | 0 ≤ y ∧ (MeasureTheory.volume {x : ℝ | y < |f x|}).toReal ≤ s}

noncomputable def embedStepVec {n : ℕ} (x : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ i : Fin n, if (i.1 : ℝ) ≤ s ∧ s < ((i.1 + 1 : ℕ) : ℝ) then x i else 0

noncomputable def funcDualNorm (t : ℝ) (ν : (ℝ → ℝ) → ℝ) (g : ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f : ℝ → ℝ, IsStepFuncOn t f ∧ ν f ≤ 1 ∧ r = ∫ s in (0 : ℝ)..t, f s * g s}

noncomputable def funcOpT (t : ℝ) (ν : (ℝ → ℝ) → ℝ) (f : ℝ → ℝ) : ℝ :=
  ν (fun s => if 0 ≤ s ∧ s < t then funcRearr f s else 0)

noncomputable def funcWaterFillLevel (t α : ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {γ : ℝ | 0 ≤ γ ∧
    ∫ s in (0 : ℝ)..(α * t), |f s| ≤ ∫ s in (0 : ℝ)..t, max (funcRearr f s) γ}

noncomputable def funcOpS (t α : ℝ) (ν : (ℝ → ℝ) → ℝ) (f : ℝ → ℝ) : ℝ :=
  ν (fun s => if 0 ≤ s ∧ s < t then max (funcRearr f s) (funcWaterFillLevel t α f) else 0)

inductive FuncSTOp : Type
  | S : ℝ → FuncSTOp
  | T : ℝ → FuncSTOp

def FuncSTOp.Valid : FuncSTOp → Prop
  | .S α => 1 < α
  | .T β => 1 < β

def FuncSTOp.factor : FuncSTOp → ℝ
  | .S α => α
  | .T β => β

def FuncSTOp.dual : FuncSTOp → FuncSTOp
  | .S α => .T α
  | .T β => .S β

structure FuncSTSpec where
  /-- Base interval length `u > 0`. -/
  u : ℝ
  /-- Base `L_1^u` scale factor `c > 0`. -/
  c : ℝ
  /-- Outermost-first list of continuous `S_α` and `T_β` operations. -/
  ops : List FuncSTOp

def FuncSTSpec.Valid (sp : FuncSTSpec) : Prop :=
  0 < sp.u ∧ 0 < sp.c ∧ ∀ op ∈ sp.ops, op.Valid

def funcHorizon (u : ℝ) : List FuncSTOp → ℝ
  | [] => u
  | op :: ops => op.factor * funcHorizon u ops

noncomputable def funcSTNormAux (u c : ℝ) : List FuncSTOp → (ℝ → ℝ) → ℝ
  | [], f => c * ∫ s in (0 : ℝ)..u, |f s|
  | .T _ :: ops, f => funcOpT (funcHorizon u ops) (funcSTNormAux u c ops) f
  | .S α :: ops, f => funcOpS (funcHorizon u ops) α (funcSTNormAux u c ops) f

noncomputable def funcSTNorm (sp : FuncSTSpec) : (ℝ → ℝ) → ℝ :=
  funcSTNormAux sp.u sp.c sp.ops

noncomputable def funcSTGrowthAux (u c : ℝ) : List FuncSTOp → ℝ → ℝ
  | [], s => c * min s u
  | .T _ :: ops, s => funcSTGrowthAux u c ops (min s (funcHorizon u ops))
  | .S α :: ops, s =>
      if s ≤ funcHorizon u ops then funcSTGrowthAux u c ops s
      else (min s (α * funcHorizon u ops) / funcHorizon u ops) *
        funcSTGrowthAux u c ops (funcHorizon u ops)

noncomputable def funcSTGrowth (sp : FuncSTSpec) : ℝ → ℝ :=
  funcSTGrowthAux sp.u sp.c sp.ops

noncomputable def contGowersStep (t β s : ℝ) : ℝ :=
  max (s / β) (s - (1 / t) * (1 - 1 / β))

noncomputable def funcGowersOrliczAux (u c : ℝ) : List FuncSTOp → ℝ → ℝ
  | [], w => c * |w|
  | .S _ :: ops, w => funcGowersOrliczAux u c ops w
  | .T β :: ops, w => contGowersStep (funcHorizon u ops) β (funcGowersOrliczAux u c ops w)

noncomputable def funcGowersOrlicz (sp : FuncSTSpec) : ℝ → ℝ :=
  funcGowersOrliczAux sp.u sp.c sp.ops

noncomputable def wordToFuncOps : {n : ℕ} → STWord n → List FuncSTOp
  | _, .base => []
  | n + 1, .stepT w => .T (((n + 1 : ℕ) : ℝ) / (n : ℝ)) :: wordToFuncOps w
  | n + 1, .stepS w => .S (((n + 1 : ℕ) : ℝ) / (n : ℝ)) :: wordToFuncOps w

noncomputable def wordToFuncSpec {n : ℕ} (w : STWord n) : FuncSTSpec :=
  ⟨1, 1, wordToFuncOps w⟩

noncomputable def funcOrliczNorm (t : ℝ) (Φ : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∫ s in (0 : ℝ)..t, Φ (|f s| / r) ≤ 1}

noncomputable def funcAmemiyaNorm (t : ℝ) (Φ : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ k : ℝ, 0 < k ∧ r = (1 + ∫ s in (0 : ℝ)..t, Φ (k * |f s|)) / k}

def IsGrowthFunction (t : ℝ) (lam : ℝ → ℝ) : Prop :=
  0 < t ∧ ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ t →
    0 < lam x ∧ lam x ≤ lam y ∧ lam y ≤ (y / x) * lam x

noncomputable def dualGrowth (lam : ℝ → ℝ) (s : ℝ) : ℝ :=
  s / lam s

noncomputable def limitGowersNorm (t : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ sp : FuncSTSpec, sp.Valid ∧ funcHorizon sp.u sp.ops = t ∧
    (∀ s : ℝ, sp.u ≤ s → s ≤ t → lam s ≤ funcSTGrowth sp s) ∧
    (∀ s : ℝ, 0 ≤ s → s < sp.u → funcRearr f s = funcRearr f 0) ∧
    r = funcSTNorm sp f}

noncomputable def growthCross (t : ℝ) (lam : ℝ → ℝ) (w : ℝ) : ℝ :=
  sInf {s : ℝ | 0 < s ∧ s ≤ t ∧ 1 ≤ w * lam s}

noncomputable def growthOrlicz (t : ℝ) (lam : ℝ → ℝ) (u : ℝ) : ℝ :=
  if |u| ≤ 1 / lam t then (lam t / t) * |u|
  else 1 / t + ∫ w in (1 / lam t)..|u|, 1 / (w * growthCross t lam w)

def IsHalfLineGrowth (lam : ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, 0 < x → x ≤ y → 0 < lam x ∧ lam x ≤ lam y ∧ lam y ≤ (y / x) * lam x) ∧
  Filter.Tendsto lam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
  Filter.Tendsto lam Filter.atTop Filter.atTop

def IsBiHalfLineGrowth (lam : ℝ → ℝ) : Prop :=
  IsHalfLineGrowth lam ∧ IsHalfLineGrowth (dualGrowth lam)

noncomputable def halfLineCross (lam : ℝ → ℝ) (w : ℝ) : ℝ :=
  sInf {s : ℝ | 0 < s ∧ 1 ≤ w * lam s}

noncomputable def halfLineGrowthOrlicz (lam : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..|u|, if w ≤ 0 then 0 else 1 / (w * halfLineCross lam w)

noncomputable def halfLineGowersNorm (lam : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ t : ℝ, IsStepFuncOn t f ∧ r = limitGowersNorm t lam f}

noncomputable def halfLineOrliczNorm (Φ : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∀ t : ℝ, 0 < t → ∫ s in (0 : ℝ)..t, Φ (|f s| / r) ≤ 1}

noncomputable def halfLineAmemiyaNorm (Φ : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ k : ℝ, 0 < k ∧
    ∀ t : ℝ, 0 < t → (1 + ∫ s in (0 : ℝ)..t, Φ (k * |f s|)) / k ≤ r}

noncomputable def fenchelConj (Φ : ℝ → ℝ) (v : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ u : ℝ, 0 ≤ u ∧ r = u * |v| - Φ u}

def IsSmoothNFunction (Φ ϕ : ℝ → ℝ) : Prop :=
  ContinuousOn ϕ (Set.Ici 0) ∧ MonotoneOn ϕ (Set.Ici 0) ∧ ϕ 0 = 0 ∧
  (∀ u : ℝ, 0 < u → 0 < ϕ u) ∧ Filter.Tendsto ϕ Filter.atTop Filter.atTop ∧
  ∀ u : ℝ, Φ u = ∫ w in (0 : ℝ)..|u|, ϕ w

noncomputable def orliczToGrowth (ϕ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 < s then 1 / sInf {u : ℝ | 0 < u ∧ 1 ≤ s * (u * ϕ u)} else 0

noncomputable def orliczInv (Φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ y ≤ Φ u}

noncomputable def greedyOrliczWord (Φ : ℝ → ℝ) : (k : ℕ) → STWord (k + 1)
  | 0 => .base
  | k + 1 =>
      let w := greedyOrliczWord Φ k
      if stFund w (k + 1) * orliczInv Φ (1 / ((k + 2 : ℕ) : ℝ)) < 1 then .stepS w
      else .stepT w

def stUnitBall {n : ℕ} (w : STWord n) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | stNorm w x ≤ 1}

def stVertices {n : ℕ} (w : STWord n) : Set (Fin n → ℝ) :=
  (stUnitBall w).extremePoints ℝ

def IsUnitExposedFace {n : ℕ} (K F : Set (Fin n → ℝ)) : Prop :=
  F.Nonempty ∧ ∃ y : Fin n → ℝ,
    (∀ x ∈ K, ∑ i : Fin n, x i * y i ≤ 1) ∧ F = {x ∈ K | ∑ i : Fin n, x i * y i = 1}

def stFacets {n : ℕ} (w : STWord n) : Set (Set (Fin n → ℝ)) :=
  {F : Set (Fin n → ℝ) | IsUnitExposedFace (stUnitBall w) F ∧
    ∀ G : Set (Fin n → ℝ), IsUnitExposedFace (stUnitBall w) G → F ⊆ G → F = G}

def blockDim : List (ℕ × ℕ) → ℕ
  | [] => 1
  | p :: bs => blockDim bs + p.1 + p.2

def blockSTWord : (bs : List (ℕ × ℕ)) → STWord (blockDim bs)
  | [] => .base
  | p :: bs => iterT p.2 (iterS p.1 (blockSTWord bs))

def IsGeometricBlocks (α : ℝ) : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: bs =>
      α * (blockDim bs : ℝ) ≤ ((blockDim bs + p.1 + p.2 : ℕ) : ℝ) ∧ IsGeometricBlocks α bs

noncomputable def blockExpConst (α : ℝ) : ℝ :=
  3 + 4 / (Real.sqrt α - 1)

def STWord.headOp : {n : ℕ} → STWord n → Option STOp
  | _, .base => none
  | _, .stepT _ => some .T
  | _, .stepS _ => some .S

def altCount : {n : ℕ} → STWord n → ℕ
  | _, .base => 0
  | _, .stepT w => altCount w + match w.headOp with | some .S => 1 | _ => 0
  | _, .stepS w => altCount w + match w.headOp with | some .T => 1 | _ => 0

noncomputable def lpNorm {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |x i| ^ p) ^ (1 / p)

def gowersDyadicBlocks : ℕ → List (ℕ × ℕ)
  | 0 => []
  | L + 1 => (4 ^ L, 2 * 4 ^ L) :: gowersDyadicBlocks L

def altSTWord : (m : ℕ) → STWord (2 * m + 1)
  | 0 => .base
  | m + 1 => .stepS (.stepT (altSTWord m))

def altTSWord : (m : ℕ) → STWord (2 * m + 1)
  | 0 => .base
  | m + 1 => .stepT (.stepS (altTSWord m))

section
open Finset Filter Topology
theorem isSTSpace_iff_stWord (n : ℕ) (ν : (Fin n → ℝ) → ℝ) :
    IsSTSpace n ν ↔ ∃ w : STWord n, ν = stNorm w := by
  sorry

theorem stNorm_isOneSymmetricNorm {n : ℕ} (w : STWord n) :
    1 ≤ n ∧ IsOneSymmetricNorm n (stNorm w) := by
  sorry

theorem opS_eq_waterFill {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hn : 1 ≤ n)
    (hν : IsOneSymmetricNorm n ν) (x : Fin (n + 1) → ℝ) :
    opS ν x = ν (waterFill x) ∧ 0 ≤ waterFillLevel x ∧
      ∑ i : Fin n, waterFill x i = ∑ j : Fin (n + 1), |x j| := by
  sorry

theorem stNorm_dual_and_fundamental {n : ℕ} (w : STWord n) :
    dualNorm (stNorm w) = stNorm w.dual ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ n →
      stNorm w (fun i : Fin n => if i.1 < m then 1 else 0) = stFund w m ∧
      stFund w m * stFund w.dual m = (m : ℝ) := by
  sorry

theorem orliczNorm_isNorm_and_amemiya_bounds {n : ℕ} {Φ : ℝ → ℝ} (hn : 1 ≤ n)
    (hΦ : IsOrliczFunction Φ) :
    (∀ x : Fin n → ℝ, 0 ≤ orliczNorm Φ x ∧ (orliczNorm Φ x = 0 ↔ x = 0) ∧
      orliczNorm Φ x ≤ amemiyaNorm Φ x ∧ amemiyaNorm Φ x ≤ 2 * orliczNorm Φ x) ∧
    (∀ (c : ℝ) (x : Fin n → ℝ), orliczNorm Φ (c • x) = |c| * orliczNorm Φ x) ∧
    (∀ x y : Fin n → ℝ, orliczNorm Φ (x + y) ≤ orliczNorm Φ x + orliczNorm Φ y) := by
  sorry

theorem gowersOrlicz_structure_and_young {n : ℕ} (w : STWord n) :
    IsOrliczFunction (gowersOrlicz w) ∧
    (∀ u : ℝ, gowersOrlicz w (-u) = gowersOrlicz w u) ∧
    Continuous (gowersOrlicz w) ∧
    ConvexOn ℝ Set.univ (gowersOrlicz w) ∧
    StrictMonoOn (gowersOrlicz w) (Set.Ici 0) ∧
    (∀ u : ℝ, gowersOrlicz w u = ∫ ξ in (0 : ℝ)..|u|, gowersOrliczDeriv w ξ) ∧
    (∀ u : ℝ, fenchelMinorant w u ≤ gowersOrlicz w u) ∧
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → v ≤ 1 →
      u * v ≤ gowersOrlicz w u + gowersOrlicz w.dual v) := by
  sorry

theorem stSpace_luxemburg_amemiya_sandwich {n : ℕ} (w : STWord n) (x : Fin n → ℝ) :
    orliczNorm (gowersOrlicz w) x ≤ stNorm w x ∧
    stNorm w x ≤ amemiyaNorm (gowersOrlicz w) x ∧
    amemiyaNorm (gowersOrlicz w) x ≤ 2 * orliczNorm (gowersOrlicz w) x := by
  sorry

theorem mathoverflow_279708_sharp_two (n : ℕ) (ν : (Fin n → ℝ) → ℝ) (h : IsSTSpace n ν) :
    ∃ Φ : ℝ → ℝ, IsOrliczFunction Φ ∧
      ∀ x : Fin n → ℝ, orliczNorm Φ x ≤ ν x ∧ ν x ≤ 2 * orliczNorm Φ x := by
  sorry

theorem mathoverflow_279708 :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n : ℕ) (ν : (Fin n → ℝ) → ℝ), IsSTSpace n ν →
        ∃ Φ : ℝ → ℝ, IsOrliczFunction Φ ∧
          ∀ x : Fin n → ℝ,
            orliczNorm Φ x ≤ ν x ∧ ν x ≤ C * orliczNorm Φ x := by
  sorry

theorem stSpace_simultaneous_constant_two_sharp (m : ℕ) (hm : 2 ≤ m)
    (Φ : ℝ → ℝ) (hΦ : IsGenOrliczFunction Φ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((∀ x, a * orliczNorm Φ x ≤ stNorm (interleavedWord m) x ∧
        stNorm (interleavedWord m) x ≤ b * orliczNorm Φ x) →
      2 - 2 / (m : ℝ) + 1 / (m : ℝ) ^ 2 ≤ b / a) ∧
    ((∀ x, a * amemiyaNorm Φ x ≤ stNorm (interleavedWord m) x ∧
        stNorm (interleavedWord m) x ≤ b * amemiyaNorm Φ x) →
      2 - 2 / (m : ℝ) + 1 / (m : ℝ) ^ 2 ≤ b / a) := by
  sorry

theorem stSpace_minimax_orlicz_constant_eq_two :
    sInf {C : ℝ | 1 ≤ C ∧
      ∀ (n : ℕ) (ν : (Fin n → ℝ) → ℝ), IsSTSpace n ν →
        ∃ Φ : ℝ → ℝ, IsOrliczFunction Φ ∧
          ∀ x : Fin n → ℝ, orliczNorm Φ x ≤ ν x ∧ ν x ≤ C * orliczNorm Φ x} = 2 ∧
    sInf {C : ℝ | 1 ≤ C ∧
      ∀ (n : ℕ) (ν : (Fin n → ℝ) → ℝ), IsSTSpace n ν →
        ∃ Φ : ℝ → ℝ, IsOrliczFunction Φ ∧
          ∀ x : Fin n → ℝ, amemiyaNorm Φ x ≤ C * ν x ∧ ν x ≤ amemiyaNorm Φ x} = 2 := by
  sorry

theorem discrete_orlicz_to_stSpace_renorming (k : ℕ) (Φ : ℝ → ℝ)
    (hΦ : IsOrliczFunction Φ) (hΦ1 : Φ 1 = 1) (x : Fin (k + 1) → ℝ) :
    (1 / 2) * orliczNorm Φ x ≤ stNorm (greedyOrliczWord Φ k) x ∧
    stNorm (greedyOrliczWord Φ k) x ≤ 8 * orliczNorm Φ x := by
  sorry

theorem stSeqSpace_luxemburg_amemiya_sandwich (U : ℕ → STOp) :
    IsGenOrliczFunction (seqGowersOrlicz U) ∧
    (∀ u : ℝ, Filter.Tendsto (fun k : ℕ => gowersOrlicz (prefixSTWord U k) u)
      Filter.atTop (nhds (seqGowersOrlicz U u))) ∧
    (IsOrliczFunction (seqGowersOrlicz U) ↔
      ¬ BddAbove (Set.range fun k : ℕ => stFund (prefixSTWord U k) (k + 1))) ∧
    (∀ x : ℕ → ℝ, MemSTSeqSpace U x ↔ MemOrliczSeqSpace (seqGowersOrlicz U) x) ∧
    (∀ x : ℕ → ℝ, MemSTSeqSpace U x →
      seqOrliczNorm (seqGowersOrlicz U) x ≤ stSeqNorm U x ∧
      stSeqNorm U x ≤ seqAmemiyaNorm (seqGowersOrlicz U) x ∧
      seqAmemiyaNorm (seqGowersOrlicz U) x ≤ 2 * seqOrliczNorm (seqGowersOrlicz U) x) := by
  sorry
end

theorem funcSTSpace_embedding_and_sandwich :
    (∀ (sp : FuncSTSpec), sp.Valid →
      IsOrliczFunction (funcGowersOrlicz sp) ∧
      (∀ s : ℝ, 0 < s → s ≤ funcHorizon sp.u sp.ops →
        funcSTNorm sp (Set.indicator (Set.Ico 0 s) (fun _ => (1 : ℝ))) = funcSTGrowth sp s) ∧
      (∀ f : ℝ → ℝ, IsStepFuncOn (funcHorizon sp.u sp.ops) f →
        funcOrliczNorm (funcHorizon sp.u sp.ops) (funcGowersOrlicz sp) f ≤ funcSTNorm sp f ∧
        funcSTNorm sp f ≤ funcAmemiyaNorm (funcHorizon sp.u sp.ops) (funcGowersOrlicz sp) f ∧
        funcAmemiyaNorm (funcHorizon sp.u sp.ops) (funcGowersOrlicz sp) f ≤
          2 * funcOrliczNorm (funcHorizon sp.u sp.ops) (funcGowersOrlicz sp) f)) ∧
    (∀ {n : ℕ} (w : STWord n),
      (wordToFuncSpec w).Valid ∧ funcHorizon 1 (wordToFuncOps w) = (n : ℝ) ∧
      funcGowersOrlicz (wordToFuncSpec w) = gowersOrlicz w ∧
      ∀ x : Fin n → ℝ, funcSTNorm (wordToFuncSpec w) (embedStepVec x) = stNorm w x) := by
  sorry

theorem funcSTNorm_growth_comparison (sp₁ sp₂ : FuncSTSpec) (a : ℝ) (f : ℝ → ℝ)
    (h₁ : sp₁.Valid) (h₂ : sp₂.Valid)
    (ht : funcHorizon sp₁.u sp₁.ops = funcHorizon sp₂.u sp₂.ops) (ha : 0 < a)
    (hf : IsStepFuncOn (funcHorizon sp₁.u sp₁.ops) f)
    (hconst : ∀ s : ℝ, 0 ≤ s → s < max sp₁.u sp₂.u → funcRearr f s = funcRearr f 0)
    (hdom : ∀ s : ℝ, max sp₁.u sp₂.u ≤ s → s ≤ funcHorizon sp₁.u sp₁.ops →
      funcSTGrowth sp₁ s ≤ a * funcSTGrowth sp₂ s) :
    funcSTNorm sp₁ f ≤ a * funcSTNorm sp₂ f := by
  sorry

theorem limitGowersSpace_duality_and_sandwich (t : ℝ) (lam : ℝ → ℝ)
    (hlam : IsGrowthFunction t lam) :
    (∀ s : ℝ, 0 < s → s ≤ t →
      limitGowersNorm t lam (Set.indicator (Set.Ico 0 s) (fun _ => (1 : ℝ))) = lam s) ∧
    (∀ f g : ℝ → ℝ, IsStepFuncOn t f → IsStepFuncOn t g →
      limitGowersNorm t lam (f + g) ≤ limitGowersNorm t lam f + limitGowersNorm t lam g) ∧
    (∀ g : ℝ → ℝ, IsStepFuncOn t g →
      funcDualNorm t (limitGowersNorm t lam) g = limitGowersNorm t (dualGrowth lam) g) ∧
    (Filter.Tendsto lam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      IsOrliczFunction (growthOrlicz t lam) ∧
      ∀ f : ℝ → ℝ, IsStepFuncOn t f →
        funcOrliczNorm t (growthOrlicz t lam) f ≤ limitGowersNorm t lam f ∧
        limitGowersNorm t lam f ≤ funcAmemiyaNorm t (growthOrlicz t lam) f ∧
        funcAmemiyaNorm t (growthOrlicz t lam) f ≤
          2 * funcOrliczNorm t (growthOrlicz t lam) f) ∧
    (¬ Filter.Tendsto lam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      0 < sInf (lam '' Set.Ioc 0 t) ∧
      ∀ f : ℝ → ℝ, IsStepFuncOn t f →
        sInf (lam '' Set.Ioc 0 t) * funcRearr f 0 ≤ limitGowersNorm t lam f ∧
        limitGowersNorm t lam f ≤ lam t * funcRearr f 0) := by
  sorry

theorem halfLineGowersSpace_and_fenchel_duality :
    (∀ (lam : ℝ → ℝ), IsHalfLineGrowth lam →
      IsOrliczFunction (halfLineGrowthOrlicz lam) ∧
      ∀ f : ℝ → ℝ, IsCompactStepFunc f →
        halfLineOrliczNorm (halfLineGrowthOrlicz lam) f ≤ halfLineGowersNorm lam f ∧
        halfLineGowersNorm lam f ≤ halfLineAmemiyaNorm (halfLineGrowthOrlicz lam) f ∧
        halfLineAmemiyaNorm (halfLineGrowthOrlicz lam) f ≤
          2 * halfLineOrliczNorm (halfLineGrowthOrlicz lam) f) ∧
    (∀ (lam : ℝ → ℝ), IsBiHalfLineGrowth lam →
      ∀ v : ℝ, fenchelConj (halfLineGrowthOrlicz lam) v =
        halfLineGrowthOrlicz (dualGrowth lam) v) ∧
    (∀ (p u : ℝ), 1 < p →
      halfLineGrowthOrlicz (fun s => if 0 < s then s ^ (1 / p) else 0) u = |u| ^ p / p) := by
  sorry

theorem orlicz_to_gowers_bijective_renorming (Φ ϕ : ℝ → ℝ) (hN : IsSmoothNFunction Φ ϕ) :
    IsBiHalfLineGrowth (orliczToGrowth ϕ) ∧
    (∀ u : ℝ, halfLineGrowthOrlicz (orliczToGrowth ϕ) u = Φ u) ∧
    (∀ v : ℝ, halfLineGrowthOrlicz (dualGrowth (orliczToGrowth ϕ)) v = fenchelConj Φ v) ∧
    (∀ (t : ℝ) (g : ℝ → ℝ), 0 < t → IsStepFuncOn t g →
      funcDualNorm t (limitGowersNorm t (orliczToGrowth ϕ)) g =
        limitGowersNorm t (dualGrowth (orliczToGrowth ϕ)) g) ∧
    (∀ f : ℝ → ℝ, IsCompactStepFunc f →
      halfLineOrliczNorm Φ f ≤ halfLineGowersNorm (orliczToGrowth ϕ) f ∧
      halfLineGowersNorm (orliczToGrowth ϕ) f ≤ halfLineAmemiyaNorm Φ f ∧
      halfLineAmemiyaNorm Φ f ≤ 2 * halfLineOrliczNorm Φ f) := by
  sorry

theorem stUnitBall_polytope_and_facet_duality {n : ℕ} (w : STWord n) :
    (stVertices w).Finite ∧
    (stFacets w).Finite ∧
    convexHull ℝ (stVertices w) = stUnitBall w ∧
    (stFacets w).ncard = (stVertices w.dual).ncard ∧
    (stVertices (STWord.stepS w)).ncard ≤ (n + 1) * (stVertices w).ncard := by
  sorry

theorem geometric_block_stPolytope_single_exp (α : ℝ) (hα : 1 < α)
    (bs : List (ℕ × ℕ)) (hbs : IsGeometricBlocks α bs) :
    ((stVertices (blockSTWord bs)).ncard : ℝ) ≤
      Real.exp (blockExpConst α * (blockDim bs : ℝ)) ∧
    ((stFacets (blockSTWord bs)).ncard : ℝ) ≤
      Real.exp (blockExpConst α * (blockDim bs : ℝ)) := by
  sorry

theorem lp_and_orlicz_dyadic_stPolytope_approximation :
    (∀ L : ℕ,
      blockDim (gowersDyadicBlocks L) = 4 ^ L ∧
      altCount (blockSTWord (gowersDyadicBlocks L)) ≤ 2 * L ∧
      (∀ x : Fin (blockDim (gowersDyadicBlocks L)) → ℝ,
        lpNorm 2 x ≤ stNorm (blockSTWord (gowersDyadicBlocks L)) x ∧
        stNorm (blockSTWord (gowersDyadicBlocks L)) x ≤ Real.sqrt 2 * lpNorm 2 x) ∧
      ((stVertices (blockSTWord (gowersDyadicBlocks L))).ncard : ℝ) ≤
        Real.exp (7 * (blockDim (gowersDyadicBlocks L) : ℝ)) ∧
      ((stFacets (blockSTWord (gowersDyadicBlocks L))).ncard : ℝ) ≤
        Real.exp (7 * (blockDim (gowersDyadicBlocks L) : ℝ))) ∧
    (∀ (p : ℝ) (n : ℕ), 1 ≤ p → 1 ≤ n →
      ∃ w : STWord n, altCount w ≤ 2 * Nat.clog 2 n ∧
        (∀ x : Fin n → ℝ, (1 / 4) * lpNorm p x ≤ stNorm w x ∧ stNorm w x ≤ 8 * lpNorm p x) ∧
        ((stVertices w).ncard : ℝ) ≤ Real.exp (13 * (n : ℝ)) ∧
        ((stFacets w).ncard : ℝ) ≤ Real.exp (13 * (n : ℝ))) ∧
    (∀ (Φ : ℝ → ℝ) (n : ℕ), IsOrliczFunction Φ → Φ 1 = 1 → 1 ≤ n →
      ∃ w : STWord n, altCount w ≤ 2 * Nat.clog 2 n ∧
        (∀ x : Fin n → ℝ,
          (1 / 4) * orliczNorm Φ x ≤ stNorm w x ∧ stNorm w x ≤ 16 * orliczNorm Φ x) ∧
        ((stVertices w).ncard : ℝ) ≤ Real.exp (13 * (n : ℝ)) ∧
        ((stFacets w).ncard : ℝ) ≤ Real.exp (13 * (n : ℝ))) := by
  sorry

theorem alternating_stPolytope_superexponential (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℝ) / 3 * (2 : ℝ) ^ m * ((2 * m + 1).factorial : ℝ) ≤
      ((stVertices (altSTWord m)).ncard : ℝ) ∧
    (2 : ℝ) / 3 * (2 : ℝ) ^ m * ((2 * m + 1).factorial : ℝ) ≤
      ((stFacets (altSTWord m)).ncard : ℝ) ∧
    (2 : ℝ) / 3 * (2 : ℝ) ^ m * ((2 * m + 1).factorial : ℝ) ≤
      ((stVertices (altTSWord m)).ncard : ℝ) ∧
    (2 : ℝ) / 3 * (2 : ℝ) ^ m * ((2 * m + 1).factorial : ℝ) ≤
      ((stFacets (altTSWord m)).ncard : ℝ) ∧
    (2 * m + 1).factorial < min (stVertices (altSTWord m)).ncard (stFacets (altSTWord m)).ncard ∧
    (2 * m + 1).factorial < min (stVertices (altTSWord m)).ncard (stFacets (altTSWord m)).ncard ∧
    (∀ x : Fin (2 * m + 1) → ℝ,
      (1 / Real.sqrt 2) * lpNorm 2 x ≤ stNorm (altSTWord m) x ∧
      stNorm (altSTWord m) x ≤ lpNorm 2 x ∧
      lpNorm 2 x ≤ stNorm (altTSWord m) x ∧
      stNorm (altTSWord m) x ≤ Real.sqrt 2 * lpNorm 2 x) := by
  sorry

end Mathoverflow279708

end
