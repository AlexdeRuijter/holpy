import sys

from holpy.pyproof.check import main

if __name__ == "__main__":  # the processes of `check --jobs` import this file again
    sys.exit(main())
