{-# OPTIONS --without-K #-}

-- The binary criteria, their two applications,
-- and the orbit comparison for eventually persistent markings.
module Supply.Criteria where

open import Supply.BinaryBlocks public using (Test; single; double; acyclic-binary)
open import Supply.Eventual public using (module Eventual)
open import Supply.SuspendedBlocks public using (suspended; module Positive)
open import Supply.LabelledBlocks public using (module Labels; module Blocks)
open import Supply.ListParameter public using (module Lists)
